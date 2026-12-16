import Fe.Sonatina.Link2.EntryInit
import Fe.Sonatina.Run

/-!
# The runtime's entry templates B4, B5, and S6 (`s4/link2/POC-PLAN.md` §3.4 B, tip T3)

The compiler synthesizes the runtime section's root function (`build_dispatch_root`) and one ABI function per recv arm
(`build_contract_recv_abi`, `crates/mir/src/runtime/synthetic.rs`); fe-spec defines what they mean, `runtime` and
`armEntry` (`Fe/Sem/Contract.lean`).  Temporary templates (decision D-C).

- B4, the root function (`runtimeRoot?`): after the prologue, `x = evm_calldata_size; y = lt x 4; br y bD bS`, block
  `bS` `a = evm_calldata_load 0; b = shr 224 a; c = trunc b i32; br_table c bD cases`.  The default block `bD` reverts
  with no data when the program has no fallback arm and calls the fallback arm's ABI function otherwise
  (`defaultOk`); each case's key is the selector of the first non-fallback arm that has it, and its block calls that
  arm's ABI function (`casesOk`), every non-fallback arm's selector a case's.  A block that calls an ABI function is
  `call w; unreachable`.
- B5 / S6, an ABI function (`recvOk`), for an arm whose effects are contract fields `effectSlot?` places, immutable
  fields (`codeField?`) or root providers whose types hold no data, of a program whose root provider holds no data: after `entryStart?`, an optional
  `v_root = obj.alloc _`, optional `decode` call (with `extract_value` projections when `rDec.ret = .agg cs`, or
  `aggRetOk` when `rDec.ret = .erased`), the addresses of the immutable fields (`takeCodeAddrs`), the call of the arm's body on decoded arguments and effect arguments, and
  either `evm_return 0 0` (`arm.returnValue = none`) or `call return_value ...; unreachable` with `noRet` on
  `return_value` (`arm.returnValue = some`).
- An immutable field's address is `s = evm_code_size; x = add s n`, `n` the two's complement of the field's distance from
  the end of the code; fe-spec's `fieldRef` computes the same address (`fieldRef_code`).  The arm's body gets it as a
  reference into code, `.stateRef .code`, and reads it with `evm_code_load` (`codeRoot1Ok`, `Link2/Obj.lean`).
- The arms the plan leaves out (`Plan.uncovered`, decision D-B) are not checked: the runtime claim excludes the calls
  that pick them (`Plan.Covers`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection stepInst stepTerm bindVals evalOp ExecBody
  ExecBlocks ExecFunc BOut FOut)

/-! ## The checks -/

/-- The value of a type that holds no data, as `emptyValue` makes it (`emptyValue_eq`), computed: an item, and
    structs, tuples and closures of such types. -/
def emptyVal? (P : Program) : Nat → TypeId → Option Value
  | fuel, ty =>
    match P.types[ty]? with
    | some info =>
      match info.kind with
      | .item => some .item
      | .tuple fields | .closure fields =>
        match fuel with
        | 0 => none
        | fuel + 1 => (fields.toList.mapM (emptyVal? P fuel)).map fun vs => .agg vs.toArray
      | .struct fields =>
        match fuel with
        | 0 => none
        | fuel + 1 => (fields.toList.mapM fun field => emptyVal? P fuel field.ty).map fun vs => .agg vs.toArray
      | _ => none
    | none => none

/-- The program's root provider holds no data: `rootObject` puts its value in a fresh cell. -/
def rootEmpty (P : Program) : Bool :=
  match P.contract.runtime.rootProvider with
  | some ty => (emptyVal? P (P.types.size + 1) ty).isSome
  | none => false

/-- An arm effect accepted at runtime entry: a contract field `effectSlot?` places, or a `rootProvider` whose type
    holds no data (`emptyVal?`). -/
def armEffectOk (P : Program) (e : EntryEffect) : Bool :=
  match e.source with
  | .contractField index => (fieldSlot? P index).isSome
  | .rootProvider => (emptyVal? P (P.types.size + 1) e.ty).isSome
  | .usesParam _ => false

/-- How far before the end of the code `fieldRef` places the immutable field `index`, in bytes. -/
def codeField? (P : Program) (index : Nat) : Option Nat :=
  (P.contract.fields[index]?).bind fun field =>
    if field.space = .code ∧ (P.contract.codeSlotCount - field.slot.val.toNat) * 32 ≤ wordMod then
      some ((P.contract.codeSlotCount - field.slot.val.toNat) * 32)
    else none

/-- The byte offset in the code of what lies `off` bytes before its end, as `fieldRef` computes it. -/
def codeAddr (I : ExecutionEnv) (off : Nat) : Nat :=
  ((UInt256.ofNat I.code.size).toNat + wordMod - off) % wordMod

/-- An arm effect accepted at runtime entry: what `armEffectOk` accepts, or an immutable field (`codeField?`). -/
def recvEffectOk (P : Program) (e : EntryEffect) : Bool :=
  armEffectOk P e || match e.source with
    | .contractField index => (codeField? P index).isSome
    | _ => false

/-- The leading pairs `s = evm_code_size; x = add s n` of an arm's ABI code, the addresses of immutable fields: the
    variable `x` and the immediate `n` of each, and what follows.  No pair sets a variable in `avoid` or the `x` of
    another. -/
def takeCodeAddrs (avoid : List Nat) : List HStmt → List (Nat × Nat) × List HStmt
  | ⟨[(s, ts)], .base (.evm .codeSize [])⟩ :: ⟨[(x, tx)], .base (.bin .add (.var s') (.imm 256 n))⟩ :: rest =>
    if s' = s ∧ s ∉ avoid ∧ x ∉ avoid then
      ((x, n) :: (takeCodeAddrs (x :: avoid) rest).1, (takeCodeAddrs (x :: avoid) rest).2)
    else ([], ⟨[(s, ts)], .base (.evm .codeSize [])⟩ ::
      ⟨[(x, tx)], .base (.bin .add (.var s') (.imm 256 n))⟩ :: rest)
  | stmts => ([], stmts)

/-- An expression producing an aggregate value directly, via `forward`, or via a pure-body call. -/
def aggExpr (recCall : FuncId → Bool) (recVar : ValueId → Bool) : Expr → Bool
  | .aggregateMake _ _ => true
  | .forward src => recVar src.value
  | .call _ g _ effs => effs.isEmpty && recCall g
  | _ => false

def noInputVal (body : Body) (v : ValueId) : Bool :=
  body.inputs.toList.all fun inp => inp.target != .value v

def noBlockParam (body : Body) (v : ValueId) : Bool :=
  body.blocks.toList.all fun blk => !blk.params.contains v

/-- `v` is never defined by an input, a block parameter, or any statement other than an aggregate-producing
    `define`. -/
def aggVar (body : Body) (recCall : FuncId → Bool) : Nat → ValueId → Bool
  | 0, _ => false
  | n + 1, v =>
    noInputVal body v && noBlockParam body v &&
    body.blocks.toList.all fun blk =>
      blk.statements.toList.all fun st =>
        match st.kind with
        | .define v' e => !(v' == v) || aggExpr recCall (aggVar body recCall n) e
        | _ => true

/-- Every return of `fid` (and any transitive aggregate-returning call) returns `.agg _` (never `.yield`). -/
def aggRetOk (P : Program) : Nat → FuncId → Bool
  | 0, _ => false
  | fuel + 1, fid =>
    match P.funcs[fid]? with
    | some { kind := .body _ _ _ _ body, .. } =>
      body.blocks.toList.all fun blk =>
        !(blk.terminator matches .yield ..) &&
        match blk.terminator with
        | .return (some op) => aggVar body (aggRetOk P fuel) (body.values.size + 1) op.value
        | _ => true
    | _ => false

/-- Optional leading `v_root = obj.alloc _` in an ABI entry block. -/
def takeObjAlloc : List HStmt → Option Nat × List HStmt
  | ⟨[(v, _)], .objAlloc _⟩ :: rest => (some v, rest)
  | stmts => (none, stmts)

/-- The U arguments of `decode` against `rDec.params`: `v_root` at `.zeroRef` for `.param 0`. -/
def decodeArgsOk (vRoot? : Option Nat) : List ParamRec → List Fe.Sonatina.Operand → Bool
  | [], [] => true
  | p :: ps, o :: os =>
    decide (p.input = .param 0 ∧ p.cls = .zeroRef) &&
      (match vRoot? with | some v => o == .var v | none => false) &&
      decodeArgsOk vRoot? ps os
  | _, _ => false

/-- Consume leading `v = extract_value vMsg idx` instructions without clobbering `vMsg`, `vRoot?`, or earlier
    extracted variables. -/
def takeExtracts (vRoot? : Option Nat) (vMsg : Nat) (cs : Fields) (seen : List Nat) :
    List HStmt → Option (List (Nat × Nat × Class) × List HStmt)
  | ⟨[(v, _)], .extractConst (.var v') idx⟩ :: rest =>
    if v' == vMsg && v != vMsg && vRoot?.all (· != v) && !seen.contains v then
      match cs.get? idx with
      | some c =>
        (takeExtracts vRoot? vMsg cs (v :: seen) rest).map fun (ex, rest') =>
          ((idx, v, c) :: ex, rest')
      | none => none
    else none
  | rest => some ([], rest)

/-- One U argument `o` of the arm call against `rArm.params`: decoded field `arm.argFields[j]` from `ex`, or an
    effect of `arm.effects` (slot immediate for a contract field, the address `cv` computes for an immutable field,
    `vRoot` for a `rootProvider`). -/
def armArgOk (P : Program) (arm : ArmPlan) (vRoot? : Option Nat) (ex : List (Nat × Nat × Class))
    (cv : List (Nat × Nat)) (p : ParamRec) (o : Fe.Sonatina.Operand) : Bool :=
  match p.input with
  | .param j =>
    arm.decode.isSome &&
    match arm.argFields[j]? with
    | some fieldIdx =>
      match ex.find? (·.1 == fieldIdx) with
      | some (_, v, c) => decide (p.cls = c) && o == .var v
      | none => false
    | none => false
  | .effect q =>
    match arm.effects.find? (·.provider == q) with
    | some e =>
      match e.source with
      | .contractField index =>
        match fieldSlot? P index with
        | some (sp, a) => decide (p.cls = .stateRef sp) && o == .imm 256 a
        | none =>
          match codeField? P index with
          | some off => decide (p.cls = .stateRef .code) && match o with
            | .var x => cv.any fun q => q.1 == x && q.2 + off == wordMod
            | _ => false
          | none => false
      | .rootProvider =>
        decide (p.cls = .zeroRef) && (match vRoot? with | some v => o == .var v | none => false)
      | .usesParam _ => false
    | none => false

def armArgsOk (P : Program) (arm : ArmPlan) (vRoot? : Option Nat) (ex : List (Nat × Nat × Class))
    (cv : List (Nat × Nat)) : List ParamRec → List Fe.Sonatina.Operand → Bool
  | [], [] => true
  | p :: ps, o :: os => armArgOk P arm vRoot? ex cv p o && armArgsOk P arm vRoot? ex cv ps os
  | _, _ => false

/-- One U argument `o` of `return_value` against `rRet.params`: `vRoot` at `.zeroRef` for `.param 0`, `vRes` at
    `cRes` for `.param 1`. -/
def retArgOk (vRoot? : Option Nat) (vRes? : Option (Nat × Class)) (p : ParamRec) (o : Fe.Sonatina.Operand) : Bool :=
  match p.input with
  | .param 0 => decide (p.cls = .zeroRef) && (match vRoot? with | some v => o == .var v | none => false)
  | .param 1 =>
    match vRes? with
    | some (v, c) => decide (p.cls = c) && o == .var v
    | none => false
  | _ => false

def retArgsOk (vRoot? : Option Nat) (vRes? : Option (Nat × Class)) :
    List ParamRec → List Fe.Sonatina.Operand → Bool
  | [], [] => true
  | p :: ps, o :: os => retArgOk vRoot? vRes? p o && retArgsOk vRoot? vRes? ps os
  | _, _ => false

/-- The tail of an arm's ABI block after calling the arm's body: `evm_return 0 0` when `arm.returnValue = none`,
    or `call return_value ...; unreachable` with `noRet` when `arm.returnValue = some ret`. -/
def recvTailOk (P : Program) (M : HModule) (fns : List FnRec) (arm : ArmPlan)
    (vRoot? : Option Nat) (vRes? : Option (Nat × Class)) (stmts : List HStmt) (term : HTerm) (used : Nat := 0) : Bool :=
  match arm.returnValue, stmts, term with
  | none, [], .base (.evmReturn (.imm 256 0) (.imm 256 0)) => true
  | some ret, [⟨[], .base (.call gRet opsRet)⟩], .base .unreachable =>
    match recOf fns gRet with
    | some rRet =>
      let fs := closureP P M fns rRet
      let B := computeBudgets P M fs
      decide (rRet.func? = some ret) && rRet.arity == 2 &&
        retArgsOk vRoot? vRes? rRet.params opsRet && !isErasedCapParamP P rRet 1 &&
        noRet M gRet && decide (used + budgetOf B rRet.symbol < Fe.Sonatina.H.heapBudget) && checkFnsB B P M fs
    | none => false
  | _, _, _ => false

/-- The arm call and tail of an arm's ABI block after optional `decode` and `extract_value`s and the addresses `cv` of
    immutable fields. -/
def recvArmAndTailOk (P : Program) (M : HModule) (fns : List FnRec) (arm : ArmPlan)
    (vRoot? : Option Nat) (ex : List (Nat × Nat × Class)) (cv : List (Nat × Nat)) (stmts : List HStmt) (term : HTerm)
    (used : Nat := 0) : Bool :=
  match stmts, term with
  | ⟨resArm, .base (.call gArm opsArm)⟩ :: rest, term =>
    match recOf fns gArm with
    | some rArm =>
      let fs := closureP P M fns rArm
      let B := computeBudgets P M fs
      let used' := used + budgetOf B rArm.symbol
      decide (rArm.func? = some arm.func) &&
        rArm.arity == (if arm.decode.isSome then arm.argFields.size else 0) &&
        armArgsOk P arm vRoot? ex cv rArm.params opsArm &&
        (List.range (if arm.decode.isSome then arm.argFields.size else 0)).all (fun i => !isErasedCapParamP P rArm i) &&
        decide (used' < Fe.Sonatina.H.heapBudget) &&
        checkFnsB B P M fs &&
        match rArm.ret, resArm with
        | .erased, [] => recvTailOk P M fns arm vRoot? none rest term used'
        | c, [(vRes, _)] =>
          c != .erased && vRoot?.all (· != vRes) &&
            recvTailOk P M fns arm vRoot? (some (vRes, c)) rest term used'
        | _, _ => false
    | none => false
  | _, _ => false

/-- The addresses of immutable fields (`takeCodeAddrs`), the arm call and the tail of an arm's ABI block after optional
    `decode` and `extract_value`s. -/
def recvCodeArmTailOk (P : Program) (M : HModule) (fns : List FnRec) (arm : ArmPlan) (vRoot? : Option Nat)
    (ex : List (Nat × Nat × Class)) (stmts : List HStmt) (term : HTerm) (used : Nat := 0) : Bool :=
  let q := takeCodeAddrs (vRoot?.toList ++ ex.map (·.2.1)) stmts
  recvArmAndTailOk P M fns arm vRoot? ex q.1 q.2 term used

/-- The body of an arm's ABI block after optional `obj.alloc`: optional `decode` call + `extract_value`s, arm
    call, and tail (`evm_return 0 0` or `return_value` + `unreachable`). -/
def recvDecodeAndRestOk (P : Program) (M : HModule) (fns : List FnRec) (arm : ArmPlan)
    (vRoot? : Option Nat) (stmts : List HStmt) (term : HTerm) : Bool :=
  match arm.decode with
  | none => recvCodeArmTailOk P M fns arm vRoot? [] stmts term 0
  | some dec =>
    match stmts with
    | ⟨resDec, .base (.call gDec opsDec)⟩ :: rest =>
      match recOf fns gDec with
      | some rDec =>
        let fs := closureP P M fns rDec
        let B := computeBudgets P M fs
        let used := budgetOf B rDec.symbol
        decide (rDec.func? = some dec) && rDec.arity == 1 &&
          decodeArgsOk vRoot? rDec.params opsDec &&
          decide (used < Fe.Sonatina.H.heapBudget) &&
          checkFnsB B P M fs &&
          match rDec.ret, resDec with
          | .erased, [] =>
            arm.argFields.isEmpty && aggRetOk P (P.funcs.size + 1) dec &&
              recvCodeArmTailOk P M fns arm vRoot? [] rest term used
          | .agg cs, [(vMsg, _)] =>
            vRoot?.all (· != vMsg) &&
              arm.argFields.toList.all (fun field => (cs.get? field).isSome) &&
              match takeExtracts vRoot? vMsg cs [] rest with
              | some (ex, rest') => recvCodeArmTailOk P M fns arm vRoot? ex rest' term used
              | none => false
          | _, _ => false
      | none => false
    | _ => false

/-- B5 / S6: the ABI function `w` of arm `i`, every effect a contract field `effectSlot?` places, an immutable field or a
    `rootProvider` whose type holds no data, the root provider holding no data: after `entryStart?`, a block with no
    phi with optional `obj.alloc`, optional `decode` call + `extract_value`s, the call of the arm's body, and
    `evm_return 0 0` or `call return_value ...; unreachable`; the plan table records `w` as arm `i`'s. -/
def recvOk (P : Program) (M : HModule) (fns : List FnRec) (i : Nat) (w : String) : Bool :=
  match P.contract.runtime.arms[i]? with
  | some arm =>
    rootEmpty P &&
      arm.effects.toList.all (recvEffectOk P) &&
      synthOk fns w (.recvAbi i) &&
      match M.func? w with
      | some f =>
        match entryStart? f arm.payable with
        | some bC =>
          match f.block? bC with
          | some ⟨_, [], stmts, term⟩ =>
            let (vRoot?, stmts') := takeObjAlloc stmts
            recvDecodeAndRestOk P M fns arm vRoot? stmts' term
          | _ => false
        | none => false
      | none => false
  | none => false

/-- A block of the dispatch that runs an arm: `call w; unreachable`, with no phi.  The ABI function `w`. -/
def callArm? (f : HFunc) (b : Nat) : Option String :=
  match f.block? b with
  | some ⟨_, [], [⟨[], .base (.call w [])⟩], .base .unreachable⟩ => some w
  | _ => none

/-- Block `b` of the dispatch runs arm `i`: the plan leaves arm `i` out, or `b` calls arm `i`'s ABI function, which
    B5 accepts. -/
def armBlockOk (P : Program) (M : HModule) (plan : Plan) (f : HFunc) (i b : Nat) : Bool :=
  decide (i ∈ plan.uncovered) || match callArm? f b with
    | some w => recvOk P M plan.fns i w
    | none => false

/-- The dispatch's default block `bD` (`DispatchDefault`): `evm_revert 0 0` when the program has no fallback arm, and
    otherwise a block that runs the first fallback arm. -/
def defaultOk (P : Program) (M : HModule) (plan : Plan) (f : HFunc) (bD : Nat) : Bool :=
  match P.contract.runtime.arms.toList.findIdx? (·.fallback) with
  | none => revertEmpty f bD
  | some i => armBlockOk P M plan f i bD

/-- The dispatch's cases against the program's arms: each case `(k, b)` is a 32-bit immediate `k`, the selector of a
    non-fallback arm, and `b` runs the first such arm; every non-fallback arm has a selector below `2 ^ 32` that is a
    case's key. -/
def casesOk (P : Program) (M : HModule) (plan : Plan) (f : HFunc) (cases : List (Fe.Sonatina.Operand × Nat)) :
    Bool :=
  cases.all (fun c => match c.1 with
    | .imm 32 k =>
      match P.contract.runtime.arms.toList.findIdx? (fun a => !a.fallback && a.selector == some k) with
      | some i => armBlockOk P M plan f i c.2
      | none => false
    | _ => false) &&
  P.contract.runtime.arms.toList.all fun a => a.fallback || match a.selector with
    | some k => decide (k < 2 ^ 32) && cases.any fun c => match c.1 with
      | .imm 32 k' => k' == k
      | _ => false
    | none => false

/-- B4 (`build_dispatch_root`): the runtime section's root function, after the prologue:
    `x = evm_calldata_size; y = lt x 4; br y bD bS`, block `bS` `a = evm_calldata_load 0; b = shr 224 a;
    c = trunc b i32; br_table c bD cases`, both with no phi.  The default block and the cases. -/
def runtimeRoot? (f : HFunc) : Option (Nat × List (Fe.Sonatina.Operand × Nat)) :=
  (prologue? f).bind fun b1 =>
    match f.block? b1 with
    | some ⟨_, [], [⟨[(x, _)], .base (.evm .calldataSize [])⟩, ⟨[(y, _)], .base (.cmp .lt (.var x') (.imm 256 4))⟩],
        .base (.br (.var y') bD bS)⟩ =>
      if x' = x ∧ y' = y then
        match f.block? bS with
        | some ⟨_, [], [⟨[(a, _)], .base (.evm .calldataLoad [.imm 256 0])⟩,
            ⟨[(b, _)], .base (.bin .shr (.imm 256 224) (.var a'))⟩,
            ⟨[(c, _)], .base (.cast .trunc (.var b') (.int 32))⟩],
            .base (.brTable (.var c') (some bD') cases)⟩ =>
          if a' = a ∧ b' = b ∧ c' = c ∧ bD' = bD then some (bD, cases) else none
        | _ => none
      else none
    | _ => none

/-- B4 and B5: the runtime section of `M` from its root function `entry` against `P`'s runtime plan, every arm the
    plan does not leave out checked; the plan table's record of the root function is its. -/
def runtimeOk (P : Program) (M : HModule) (entry : String) (plan : Plan) : Bool :=
  synthOk plan.fns entry .runtimeRoot && match (M.func? entry).bind fun f => (runtimeRoot? f).map (f, ·) with
    | some (f, bD, cases) => defaultOk P M plan f bD && casesOk P M plan f cases
    | none => false

/-! ## fe-spec's arm selection -/

section Spec


/-- The arm of `P`'s runtime plan fe-spec's `runtime` runs on calldata `cd`, by its index: the first non-fallback arm
    whose selector is the calldata's, or else the first fallback arm; `none` when it reverts with no data
    (`runtime_exec_armOf`). -/
def armOf (P : Program) (cd : ByteArray) : Option Nat :=
  let arms := P.contract.runtime.arms
  let otherwise := arms.findIdx? (·.fallback)
  if cd.size < 4 then otherwise
  else (arms.findIdx? fun a => !a.fallback && a.selector == some (bytesNat (cd.readWithPadding 0 32) / 2 ^ 224)) <|>
    otherwise

/-- The call picks no arm the plan leaves out. -/
def Plan.Covers (plan : Plan) (P : Program) (I : ExecutionEnv) : Prop :=
  ∀ i, armOf P I.calldata = some i → i ∉ plan.uncovered

theorem list_find?_eq {α : Type} {p : α → Bool} : ∀ {l : List α}, l.find? p = (l.findIdx? p).bind (l[·]?)
  | [] => rfl
  | a :: l => by
    rw [List.find?_cons, List.findIdx?_cons]
    cases hp : p a
    · simp [list_find?_eq (l := l), Option.bind_map]
    · simp

theorem array_find?_eq {α : Type} {p : α → Bool} (xs : Array α) : xs.find? p = (xs.findIdx? p).bind (xs[·]?) := by
  obtain ⟨l⟩ := xs
  simp [list_find?_eq]

/-- The run of the arm of index `i` of `P`'s runtime plan (`armEntry`), or, for none, the revert with no data. -/
def armRun {ρ σ : Type} (P : Program) (host : Fe.Host.Host ρ σ) : Option Nat → InterpM ρ σ Empty
  | some i => armEntry P host (P.contract.runtime.arms[i]?.getD default)
  | none => liftHost (Fe.M.revert ByteArray.empty)

/-- **fe-spec's runtime entry runs the arm `armOf` picks**: on the EVM host, from any cells and world, on a call whose
    calldata is shorter than `2 ^ 64` bytes, `runtime` runs `armEntry` of the arm of index `i` when
    `armOf P I.calldata = some i`, and reverts with no data when it is `none`.  So `armOf` is the specification's own
    selection, for every program. -/
theorem runtime_exec_armOf (P : Program) (regionLen : Nat) (creations : List (String × ByteArray)) {I : ExecutionEnv}
    (hc : CalldataFits I) (s : InterpState) (w : World) :
    (((runtime P (specHost regionLen creations)).run s).run).exec I w =
      (((armRun P (specHost regionLen creations) (armOf P I.calldata)).run s).run).exec I w := by
  have hsz : (UInt256.ofNat I.calldata.size).toNat = I.calldata.size :=
    UInt256.toNat_ofNat_of_lt (Nat.lt_trans hc (by decide))
  have hfb : ∀ (o : Option ArmPlan), (o = P.contract.runtime.arms.find? (·.fallback)) →
      (((match o with
        | some arm => armEntry P (specHost regionLen creations) arm
        | none => liftHost (Fe.M.revert ByteArray.empty) : InterpM Fe.EVM.Env World Empty).run s).run).exec I w =
      (((armRun P (specHost regionLen creations) (P.contract.runtime.arms.findIdx? (·.fallback))).run s).run).exec
        I w := by
    intro o ho
    rw [array_find?_eq] at ho
    cases hi : P.contract.runtime.arms.findIdx? (·.fallback) with
    | none => rw [hi] at ho; subst ho; rfl
    | some i =>
      rw [hi, Option.bind_some] at ho
      subst ho
      obtain ⟨hlt, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp [armRun, Array.getElem?_eq_getElem hlt]
  unfold runtime armOf
  simp only [go_bind, Fe.M.exec_bind, exec_liftHost, specHost_callDataSize, specHost_callDataRead, Fe.EVM.calldatasize,
    Fe.M.exec_read, Fe.M.exec_pure, hsz]
  by_cases hlt : I.calldata.size < 4
  · simp only [hlt, ite_true]
    exact hfb _ rfl
  · simp only [hlt, ite_false]
    rw [go_bind, Fe.M.exec_bind, exec_liftHost]
    simp only [Fe.M.exec_bind, Fe.M.exec_read, Fe.M.exec_pure]
    rw [array_find?_eq]
    cases hi : Array.findIdx?
        (fun a => !a.fallback && a.selector == some (bytesNat (I.calldata.readWithPadding 0 32) / 2 ^ 224))
        P.contract.runtime.arms with
    | none => exact hfb _ rfl
    | some i =>
      obtain ⟨hlt', -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp [armRun, Array.getElem?_eq_getElem hlt']

end Spec

/-! ## An arm's entry, for an arm B5 / S6 covers -/

section Arm

variable {ρ σ : Type}

/-- `armEntry` rewritten to use `payGuard`. -/
theorem armEntry_eq {P : Program} {arm : ArmPlan} (host : Fe.Host.Host ρ σ) :
    armEntry P host arm = (do
      payGuard arm.payable host
      let root ← rootObject P
      let args ← match arm.decode with
        | some decode => do
          let .agg fields ← callFunc P host decode #[root]
            | malformed s!"{arm.name}: decoded message is no struct"
          arm.argFields.mapM fun field => expectSome s!"{arm.name}: no field {field}" fields[field]?
        | none => pure #[]
      let effects ← entryEffects P host arm.effects
      let result ← callFunc P host arm.func args effects
      match arm.returnValue with
      | some returnValue => do
        let _ ← callFunc P host returnValue #[root, result]
        malformed s!"{arm.name}: `return_value` returned"
      | none => liftHost (Fe.M.stop ByteArray.empty)) := by
  unfold armEntry payGuard
  cases arm.payable <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, pure_bind] <;> rfl

theorem list_mapM_option {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f : α → m β} {g : α → Option β} :
    ∀ {l : List α} {vs : List β}, l.mapM g = some vs → (∀ x ∈ l, ∀ y, g x = some y → f x = pure y) →
      l.mapM f = pure vs
  | [], vs, hg, _ => by simp at hg; subst hg; rfl
  | x :: l, vs, hg, h => by
    cases hx : g x with
    | none => simp [List.mapM_cons, hx] at hg
    | some y =>
      cases hl : l.mapM g with
      | none => simp [List.mapM_cons, hx, hl] at hg
      | some ys =>
        simp only [List.mapM_cons, hx, hl, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
          Option.some.injEq] at hg
        subst hg
        rw [List.mapM_cons, h x List.mem_cons_self y hx,
          list_mapM_option hl (fun z hz => h z (List.mem_cons_of_mem _ hz))]
        simp

theorem array_mapM_option {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f : α → m β} {g : α → Option β}
    {xs : Array α} {vs : List β} (hg : xs.toList.mapM g = some vs)
    (h : ∀ x ∈ xs.toList, ∀ y, g x = some y → f x = pure y) : xs.mapM f = pure vs.toArray := by
  rw [Array.mapM_eq_mapM_toList, list_mapM_option hg h]
  simp

/-- `emptyValue` gives what `emptyVal?` computes, with no host operation and no cell. -/
theorem emptyValue_eq {P : Program} :
    ∀ (fuel : Nat) (ty : TypeId) (v : Value), emptyVal? P fuel ty = some v →
      (emptyValue P fuel ty : InterpM ρ σ Value) = pure v := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty v h
    unfold emptyVal? at h
    unfold emptyValue
    cases hty : P.types[ty]? with
    | none => simp [hty] at h
    | some info =>
      simp only [hty] at h
      simp only [typeInfo, hty, expectSome_some, pure_bind]
      cases hk : info.kind <;> simp only [hk] at h ⊢ <;> cases h
      rfl
  | succ fuel ih =>
    intro ty v h
    unfold emptyVal? at h
    unfold emptyValue
    cases hty : P.types[ty]? with
    | none => simp [hty] at h
    | some info =>
      simp only [hty] at h
      simp only [typeInfo, hty, expectSome_some, pure_bind]
      cases hk : info.kind <;> simp only [hk] at h ⊢ <;> try cases h
      · rfl
      all_goals
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [array_mapM_option hvs (fun x _ y hy => ih _ y hy)]
        rfl

/-- The root object of a program whose root provider holds no data: a fresh cell, cells kept, the world unchanged. -/
theorem rootObject_exec_cell {P : Program} (h : rootEmpty P = true) {I : ExecutionEnv}
    (s : InterpState) (w : World) :
    ∃ id s', (((rootObject P : InterpM Fe.EVM.Env World Value).run s).run).exec I w =
        some (.ok (.ok (.ref (.cell id []), s'), w)) ∧
      CellsKeep s.cells.size s s' := by
  unfold rootEmpty at h
  cases hrp : P.contract.runtime.rootProvider with
  | none => simp [hrp] at h
  | some ty =>
    simp only [hrp] at h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    refine ⟨s.cells.size, { s with cells := s.cells.push (some v), tys := s.tys.push ty }, ?_, ?_⟩
    · simp [rootObject, hrp, emptyValue_eq _ _ _ hv]
      rfl
    · refine ⟨by simp, fun id hid _ => ?_, fun _ h _ => by simp at h, fun id hid x hx => ⟨x, by dsimp only; simp [Array.getElem?_push, Nat.ne_of_lt hid, hx]⟩⟩
      simp [Array.getElem?_push_lt hid]

/-- The root object of a program whose root provider holds no data: a fresh cell, the world unchanged. -/
theorem rootObject_exec {P : Program} (h : rootEmpty P = true) {I : ExecutionEnv} (s : InterpState) (w : World) :
    ∃ v s', (((rootObject P : InterpM Fe.EVM.Env World Value).run s).run).exec I w = some (.ok (.ok (v, s'), w)) := by
  obtain ⟨id, s', hx, -⟩ := rootObject_exec_cell h s w
  exact ⟨.ref (.cell id []), s', hx⟩

/-- How an accepted entry effect relates to its `Ref` in a run under `I`. -/
def EffectRefRel (I : ExecutionEnv) (P : Program) (e : EntryEffect) (ref : Ref) : Prop :=
  plainRef ref = true ∧
  match e.source with
  | .contractField idx => (∀ sp a, fieldSlot? P idx = some (sp, a) → ref = .host sp a none) ∧
    ∀ off, codeField? P idx = some off → ref = .host .code (codeAddr I off) none
  | .rootProvider => ∃ id, ref = .cell id []
  | .usesParam _ => False

/-- `fieldRef` of an immutable field: the place `off` bytes before the end of the code. -/
theorem fieldRef_code {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {index off : Nat}
    (h : codeField? P index = some off) (I : ExecutionEnv) (s : InterpState) (w : World) :
    (((fieldRef P (specHost regionLen creations) index : InterpM Fe.EVM.Env World Ref).run s).run).exec I w =
      some (.ok (.ok (.host .code (codeAddr I off) none, s), w)) := by
  unfold codeField? at h
  obtain ⟨field, hf, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next hc =>
    cases h
    unfold fieldRef
    simp only [hf, expectSome_some, pure_bind, hc.1]
    simp [go_liftHost, specHost_codeSize, Fe.EVM.codesize, Fe.M.exec_read, Fe.M.exec_map, codeAddr]
    rfl
  · cases h

theorem entryEffect_exec {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {e : EntryEffect}
    (he : recvEffectOk P e = true) {I : ExecutionEnv} (s : InterpState) (w : World) :
    ∃ ref s', (((match e.source with
        | .contractField field => do pure (e.provider, ← fieldRef P (specHost regionLen creations) field)
        | .rootProvider => do
          pure (e.provider, .cell (← newCell e.ty (some (← emptyValue P (P.types.size + 1) e.ty))) [])
        | .usesParam _ => malformed s!"entry effect of provider {e.provider}" :
          InterpM Fe.EVM.Env World (Nat × Ref)).run s).run).exec I w =
        some (.ok (.ok ((e.provider, ref), s'), w)) ∧
      CellsKeep s.cells.size s s' ∧ EffectRefRel I P e ref := by
  cases hs : e.source with
  | contractField index =>
    cases hfs : fieldSlot? P index with
    | none =>
      have hc : (codeField? P index).isSome = true := by simpa [recvEffectOk, armEffectOk, hs, hfs] using he
      obtain ⟨off, hoff⟩ := Option.isSome_iff_exists.mp hc
      refine ⟨.host .code (codeAddr I off) none, s, ?_, CellsKeep.refl _ _, ?_⟩
      · rw [exec_bind_ok (fieldRef_code hoff I s w)]
        rfl
      · unfold EffectRefRel
        rw [hs]
        dsimp only
        exact ⟨rfl, fun _ _ h => (by rw [hfs] at h; cases h), fun off' h => (by rw [hoff] at h; cases h; rfl)⟩
    | some spa =>
      obtain ⟨sp, a⟩ := spa
      unfold fieldSlot? at hfs
      obtain ⟨field, hf, hfs⟩ := Option.bind_eq_some_iff.mp hfs
      split at hfs
      · next hc =>
        cases hfs
        refine ⟨.host field.space field.slot.val.toNat none, s, ?_, CellsKeep.refl _ _, ?_⟩
        · simp [fieldRef_eq hf hc.1 hc.2]
        · unfold EffectRefRel
          rw [hs]
          refine ⟨rfl, fun sp' a' h => ?_, fun off h => ?_⟩
          · simp only [fieldSlot?, hf, Option.bind_some, hc.1, hc.2] at h
            rcases h with ⟨rfl, rfl⟩
            rfl
          · exfalso
            simp only [codeField?, hf, Option.bind_some] at h
            split at h
            · next hc' => rcases hc.1 with h1 | h1 <;> rw [hc'.1] at h1 <;> cases h1
            · cases h
      · cases hfs
  | rootProvider =>
    simp only [recvEffectOk, armEffectOk, hs, Bool.or_false] at he
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp he
    refine ⟨.cell s.cells.size [], { s with cells := s.cells.push (some v), tys := s.tys.push e.ty }, ?_, ?_, ?_⟩
    · simp [emptyValue_eq _ _ _ hv, newCell]
    · refine ⟨by simp, fun id hid _ => ?_, fun _ h _ => by simp at h, fun id hid x hx => ⟨x, by dsimp only; simp [Array.getElem?_push, Nat.ne_of_lt hid, hx]⟩⟩
      simp [Array.getElem?_push_lt hid]
    · unfold EffectRefRel
      rw [hs]
      exact ⟨rfl, ⟨s.cells.size, rfl⟩⟩
  | usesParam _ =>
    simp [recvEffectOk, armEffectOk, hs] at he

theorem entryEffects_list_exec {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} : ∀ {es : List EntryEffect}, (∀ e ∈ es, recvEffectOk P e = true) → ∀ (s : InterpState) (w : World),
      ∃ refs s', (((es.mapM fun e => match e.source with
          | .contractField field => do pure (e.provider, ← fieldRef P (specHost regionLen creations) field)
          | .rootProvider => do
            pure (e.provider, .cell (← newCell e.ty (some (← emptyValue P (P.types.size + 1) e.ty))) [])
          | .usesParam _ => malformed s!"entry effect of provider {e.provider}" :
            InterpM Fe.EVM.Env World (List (Nat × Ref))).run s).run).exec I w =
          some (.ok (.ok (refs, s'), w)) ∧
        CellsKeep s.cells.size s s' ∧
        (∀ p ∈ refs, plainRef p.2 = true) ∧
        (∀ q e, es.find? (·.provider == q) = some e →
          ∃ ref, (refs.find? (·.1 == q)).map (·.2) = some ref ∧ EffectRefRel I P e ref)
  | [], _, s, w => ⟨[], s, rfl, CellsKeep.refl _ _, (fun _ h => by cases h), (fun _ _ h => by rw [List.find?_nil] at h; cases h)⟩
  | e :: es, he, s, w => by
    obtain ⟨ref, s₁, h1, hk1, hrel1⟩ := entryEffect_exec (regionLen := regionLen) (creations := creations) (he e List.mem_cons_self) s w
    obtain ⟨refs, s₂, h2, hk2, hpl, hfind⟩ :=
      entryEffects_list_exec (fun x hx => he x (List.mem_cons_of_mem _ hx)) s₁ w
    refine ⟨(e.provider, ref) :: refs, s₂, ?_, hk1.trans (hk2.mono hk1.1) rfl, ?_, ?_⟩
    · rw [List.mapM_cons, exec_bind_ok h1, exec_bind_ok h2]
      rfl
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hrel1.1
      · exact hpl p hp
    · intro q e' hfe
      rw [List.find?_cons] at hfe
      rw [List.find?_cons]
      cases hq : (e.provider == q) with
      | true =>
        simp only [hq, Option.some.injEq] at hfe
        subst hfe
        exact ⟨ref, by simp, hrel1⟩
      | false =>
        simp only [hq] at hfe ⊢
        exact hfind q e' hfe

theorem entryEffects_exec {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {effects : Array EntryEffect} (he : ∀ e ∈ effects.toList, recvEffectOk P e = true) {I : ExecutionEnv} (s : InterpState) (w : World) :
    ∃ refs s', (((entryEffects P (specHost regionLen creations) effects).run s).run).exec I w = some (.ok (.ok (refs, s'), w)) ∧
      CellsKeep s.cells.size s s' ∧ EffectsOk refs ∧
      ∀ q e, effects.find? (·.provider == q) = some e →
        ∃ ref, (refs.find? (·.1 == q)).map (·.2) = some ref ∧ EffectRefRel I P e ref := by
  obtain ⟨refs, s', h1, hk, hpl, hfind⟩ := entryEffects_list_exec (regionLen := regionLen) (creations := creations) (I := I) he s w
  refine ⟨refs.toArray, s', ?_, hk, ?_, ?_⟩
  · unfold entryEffects
    rw [Array.mapM_eq_mapM_toList, go_map, Fe.M.exec_bind]
    erw [h1]
    rfl
  · intro q ref hm
    exact hpl (q, ref) (by simpa using hm)
  · intro q e hfe
    obtain ⟨ref, hmr, hrel⟩ := hfind q e (by simpa using hfe)
    exact ⟨ref, by simpa using hmr, hrel⟩

/-! ### Aggregate-return invariant for `rDec.ret = .erased` -/

section AggRet

private def aggRecFn (P : Program) : Nat → FuncId → Bool
  | 0, _ => false
  | f + 1, g => aggRetOk P f g

private def IsAggVar (P : Program) (fuel : Nat) (body : Body) (v : ValueId) : Prop :=
  ∃ n, aggVar body (aggRecFn P fuel) n v = true

private theorem array_getElem?_mem {α : Type} {xs : Array α} {i : Nat} {x : α} (h : xs[i]? = some x) :
    x ∈ xs := by
  obtain ⟨l⟩ := xs
  exact Array.mem_def.mpr (List.mem_of_getElem? (by simpa using h))

private theorem isAggVar_noInput {P : Program} {fuel : Nat} {body : Body} {v : ValueId}
    (h : IsAggVar P fuel body v) : noInputVal body v = true := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => simp [aggVar] at hn
  | succ n => simp only [aggVar, Bool.and_eq_true] at hn; exact hn.1.1

private theorem isAggVar_noParam {P : Program} {fuel : Nat} {body : Body} {v : ValueId}
    (h : IsAggVar P fuel body v) : noBlockParam body v = true := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => simp [aggVar] at hn
  | succ n => simp only [aggVar, Bool.and_eq_true] at hn; exact hn.1.2

private theorem isAggVar_stmt {P : Program} {fuel : Nat} {body : Body} {v : ValueId}
    (h : IsAggVar P fuel body v) {blk : Block} (hb : blk ∈ body.blocks) {st : Statement} (hst : st ∈ blk.statements)
    {e : Expr} (hk : st.kind = .define v e) :
    (∃ ty fs, e = .aggregateMake ty fs) ∨
      (∃ src, e = .forward src ∧ IsAggVar P fuel body src.value) ∨
      (∃ sp g args, e = .call sp g args #[] ∧ ∃ f', fuel = f' + 1 ∧ aggRetOk P f' g = true) := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => simp [aggVar] at hn
  | succ n =>
    simp only [aggVar, Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff] at hn
    have hs := hn.2 blk hb st hst
    rw [hk] at hs
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_or] at hs
    cases e with
    | aggregateMake ty fs => exact .inl ⟨ty, fs, rfl⟩
    | forward src => exact .inr (.inl ⟨src, rfl, ⟨n, hs⟩⟩)
    | call sp g args effs =>
      simp only [aggExpr, Bool.and_eq_true, Array.isEmpty_iff] at hs
      cases fuel with
      | zero => simp [aggRecFn] at hs
      | succ f' => exact .inr (.inr ⟨sp, g, args, by rw [hs.1], f', rfl, hs.2⟩)
    | _ => simp [aggExpr] at hs

private def ThenAgg (P : Program) (fuel : Nat) (body : Body) : Then → Prop
  | .load v _ | .borrow v _ _ => ¬ IsAggVar P fuel body v
  | .effect c => ¬ IsAggVar P fuel body c.result
  | _ => True

private def GotAgg (P : Program) (fuel : Nat) (body : Body) : Got → Prop
  | .load v | .hold v _ _ => ¬ IsAggVar P fuel body v
  | .effect c _ => ¬ IsAggVar P fuel body c.result
  | _ => True

private def ItemAgg (P : Program) (fuel : Nat) (body : Body) : Item → Prop
  | .define v x => IsAggVar P fuel body v → ∃ fs, x = .agg fs
  | .invoke v g _ _ _ => IsAggVar P fuel body v → ∃ f', fuel = f' + 1 ∧ aggRetOk P f' g = true
  | .walk _ _ _ t | .located _ _ _ t => ThenAgg P fuel body t
  | .got _ g => GotAgg P fuel body g
  | _ => True

private def FrameAgg (P : Program) (fuel : Nat) (fr : Frame) : Prop :=
  aggRetOk P fuel fr.func = true ∧
  (∃ fn owner proj di res, P.funcs[fr.func]? = some fn ∧ fn.kind = .body owner proj di res fr.body) ∧
  (∀ v x, fr.env[v]? = some (some x) → IsAggVar P fuel fr.body v → ∃ fs, x = .agg fs) ∧
  (∀ it ∈ fr.work, ItemAgg P fuel fr.body it)

private def FrameOrNone (P : Program) : Frame → Option Nat → Prop
  | fr, some fuel => FrameAgg P fuel fr
  | _, none => True

private inductive StackAgg (P : Program) : List Frame → List (Option Nat) → Prop
  | base {fuel fr} : FrameAgg P fuel fr → StackAgg P [fr] [some fuel]
  | push {fr caller rest t tc ts} :
      StackAgg P (caller :: rest) (tc :: ts) → FrameOrNone P fr t →
      (∀ f, tc = some f → match caller.pending with
        | some ⟨.define v, _⟩ => IsAggVar P f caller.body v → ∃ f', t = some f'
        | _ => True) →
      StackAgg P (fr :: caller :: rest) (t :: tc :: ts)

private theorem StackAgg.replaceHead {P : Program} {fr fr' : Frame} {rest : List Frame} {t : Option Nat}
    {ts : List (Option Nat)} (hs : StackAgg P (fr :: rest) (t :: ts)) (h : FrameOrNone P fr' t) :
    StackAgg P (fr' :: rest) (t :: ts) := by
  cases hs with
  | base _ => exact .base h
  | push hr _ hp => exact .push hr h hp

private theorem StackAgg.cons_cases {P : Program} {fr : Frame} {rest : List Frame} {tags : List (Option Nat)}
    (hs : StackAgg P (fr :: rest) tags) :
    (∃ fuel, rest = [] ∧ tags = [some fuel] ∧ FrameAgg P fuel fr) ∨
    (∃ caller rest' t tc ts, rest = caller :: rest' ∧ tags = t :: tc :: ts ∧
      StackAgg P (caller :: rest') (tc :: ts) ∧ FrameOrNone P fr t ∧
      (∀ f, tc = some f → match caller.pending with
        | some ⟨.define v, _⟩ => IsAggVar P f caller.body v → ∃ f', t = some f'
        | _ => True)) := by
  cases hs with
  | base hfa => exact .inl ⟨_, rfl, rfl, hfa⟩
  | push hr hfr hp => exact .inr ⟨_, _, _, _, _, rfl, rfl, hr, hfr, hp⟩

private theorem exec_bind_inv {α β : Type} {m : InterpM Fe.EVM.Env World α} {k : α → InterpM Fe.EVM.Env World β}
    {s s' : InterpState} {w w' : World} {I : ExecutionEnv} {b : β}
    (h : (((m >>= k).run s).run).exec I w = some (.ok (.ok (b, s'), w'))) :
    ∃ a s₁ w₁, ((m.run s).run).exec I w = some (.ok (.ok (a, s₁), w₁)) ∧
      (((k a).run s₁).run).exec I w₁ = some (.ok (.ok (b, s'), w')) := by
  rw [go_bind, Fe.M.exec_bind] at h
  cases hm : ((m.run s).run).exec I w with
  | none => rw [hm] at h; cases h
  | some r =>
    rw [hm] at h
    cases r with
    | error e => cases h
    | ok p =>
      obtain ⟨e?, w₁⟩ := p
      cases e? with
      | error e => cases h
      | ok q =>
        cases q with
        | mk a s₁ => exact ⟨a, s₁, w₁, rfl, h⟩

private theorem exec_map_inv {α β : Type} {f : α → β} {m : InterpM Fe.EVM.Env World α}
    {s s' : InterpState} {w w' : World} {I : ExecutionEnv} {b : β}
    (h : (((f <$> m).run s).run).exec I w = some (.ok (.ok (b, s'), w'))) :
    ∃ a, ((m.run s).run).exec I w = some (.ok (.ok (a, s'), w')) ∧ b = f a := by
  rw [go_map, Fe.M.exec_bind] at h
  cases hm : ((m.run s).run).exec I w with
  | none => rw [hm] at h; cases h
  | some r =>
    rw [hm] at h
    cases r with
    | error e => cases h
    | ok p =>
      obtain ⟨e?, w₁⟩ := p
      cases e? with
      | error e => cases h
      | ok q =>
        cases q with
        | mk a s₁ => cases h; exact ⟨a, rfl, rfl⟩

private theorem exec_pure_inv {α : Type} {a b : α} {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (h : (((pure a : InterpM Fe.EVM.Env World α).run s).run).exec I w = some (.ok (.ok (b, s'), w'))) :
    b = a ∧ s' = s ∧ w' = w := by
  cases h; exact ⟨rfl, rfl, rfl⟩

private theorem exec_throw_ne {α : Type} {e : SpecError} {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    {a : α} (h : (((throwThe SpecError e : InterpM Fe.EVM.Env World α).run s).run).exec I w =
      some (.ok (.ok (a, s'), w'))) : False := by
  cases h

private theorem exec_expectSome_inv {α : Type} {msg : String} {o : Option α} {s s' : InterpState}
    {w w' : World} {I : ExecutionEnv} {a : α}
    (h : (((expectSome msg o : InterpM Fe.EVM.Env World α).run s).run).exec I w =
      some (.ok (.ok (a, s'), w'))) : o = some a ∧ s' = s ∧ w' = w := by
  unfold expectSome at h
  cases o with
  | none => exact absurd h exec_throw_ne
  | some x => obtain ⟨rfl, rfl, rfl⟩ := exec_pure_inv h; exact ⟨rfl, rfl, rfl⟩

private theorem exec_liftHost_inv {α : Type} {m : Fe.EVM.FeM α} {s s' : InterpState} {w w' : World}
    {I : ExecutionEnv} {a : α}
    (h : (((liftHost m : InterpM Fe.EVM.Env World α).run s).run).exec I w =
      some (.ok (.ok (a, s'), w'))) : s' = s := by
  rw [exec_liftHost] at h
  cases hm : m.exec I w with
  | none => simp only [hm] at h; cases h
  | some r =>
    cases r with
    | error e => simp only [hm] at h; cases h
    | ok p => simp only [hm] at h; rcases h with ⟨_, rfl⟩; rfl

private theorem frameAgg_define {P : Program} {fuel : Nat} {fr fr' : Frame} {v : ValueId} {x : Value}
    {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hf : FrameAgg P fuel fr)
    (hd : (((fr.define v x : InterpM Fe.EVM.Env World Frame).run s).run).exec I w =
      some (.ok (.ok (fr', s'), w')))
    (hx : IsAggVar P fuel fr.body v → ∃ fs, x = .agg fs) :
    FrameAgg P fuel fr' := by
  unfold Frame.define at hd
  split at hd
  · obtain ⟨rfl, rfl, rfl⟩ := exec_pure_inv hd
    refine ⟨hf.1, hf.2.1, ?_, hf.2.2.2⟩
    intro u y hu hagg
    simp only [Array.getElem?_set] at hu
    split at hu
    · next heq => cases hu; exact hx (by simpa [heq] using hagg)
    · exact hf.2.2.1 u y hu hagg
  · exact absurd hd exec_throw_ne

private theorem frameAgg_define_eq {fr fr' : Frame} {v : ValueId} {x : Value}
    {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hd : (((fr.define v x : InterpM Fe.EVM.Env World Frame).run s).run).exec I w =
      some (.ok (.ok (fr', s'), w'))) :
    fr'.func = fr.func ∧ fr'.body = fr.body ∧ fr'.work = fr.work ∧ fr'.pending = fr.pending := by
  unfold Frame.define at hd
  split at hd
  · obtain ⟨rfl, -, -⟩ := exec_pure_inv hd; exact ⟨rfl, rfl, rfl, rfl⟩
  · exact absurd hd exec_throw_ne

private theorem frameAgg_applyFlags {P : Program} {fuel : Nat} {fr fr' : Frame} {pt : DropPoint}
    {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hf : FrameAgg P fuel fr)
    (ha : (((fr.applyFlags pt : InterpM Fe.EVM.Env World Frame).run s).run).exec I w =
      some (.ok (.ok (fr', s'), w'))) :
    fr'.func = fr.func ∧ fr'.body = fr.body ∧ fr'.env = fr.env ∧ fr'.work = fr.work ∧
      fr'.pending = fr.pending ∧ FrameAgg P fuel fr' := by
  unfold Frame.applyFlags at ha
  cases hd : fr.body.drops with
  | none =>
    rw [hd] at ha
    obtain ⟨rfl, rfl, rfl⟩ := exec_pure_inv ha
    exact ⟨rfl, rfl, rfl, rfl, rfl, hf⟩
  | some d =>
    simp only [hd] at ha
    obtain ⟨flags', s1, w1, -, hp⟩ := exec_bind_inv ha
    obtain ⟨rfl, rfl, rfl⟩ := exec_pure_inv hp
    exact ⟨rfl, rfl, rfl, rfl, rfl, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩

private theorem frameAgg_next {P : Program} {fuel : Nat} {fr fr' : Frame}
    {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hf : FrameAgg P fuel fr)
    (hn : (((fr.next : InterpM Fe.EVM.Env World Frame).run s).run).exec I w =
      some (.ok (.ok (fr', s'), w'))) :
    FrameAgg P fuel fr' ∧ fr'.pending = fr.pending ∧ fr'.body = fr.body := by
  unfold Frame.next at hn
  obtain ⟨stmt, s1, w1, hs1, hap⟩ := exec_bind_inv hn
  obtain ⟨fr1, s2, w2, hap, hp⟩ := exec_bind_inv hap
  obtain ⟨rfl, rfl, rfl⟩ := exec_pure_inv hp
  have h := frameAgg_applyFlags hf hap
  exact ⟨⟨h.2.2.2.2.2.1,
    by obtain ⟨fn, ow, pr, di, res, hfn, hk⟩ := h.2.2.2.2.2.2.1
       exact ⟨fn, ow, pr, di, res, h.1 ▸ hfn, h.2.1 ▸ hk⟩,
    by simpa [h.2.1, h.2.2.1] using h.2.2.2.2.2.2.2.1,
    fun _ hit => by cases hit⟩, h.2.2.2.2.1, h.2.1⟩

private theorem enterInputEnd_frameAgg {P : Program} {fuel : Nat} {frA frB : Frame}
    {inp : Input} {ty : TypeId} {v : Value} {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hfa : FrameAgg P fuel frA)
    (hno : ∀ valId, inp.target = .value valId → ¬ IsAggVar P fuel frA.body valId)
    (he : (((match inp.target with
      | .value value => do frA.define value (← materialize P ty v)
      | .root root => do
        let some (some (Ref.cell cell [])) := frA.roots[root]? | malformed "input root with no cell"
        writeCell cell [] (← materialize P ty v)
        pure frA : InterpM Fe.EVM.Env World Frame).run s).run).exec I w = some (.ok (.ok (frB, s'), w'))) :
    FrameAgg P fuel frB ∧ frB.body = frA.body := by
  cases ht : inp.target with
  | value valId =>
    simp only [ht] at he
    obtain ⟨mval, sE, wE, -, hdef⟩ := exec_bind_inv he
    have hfaB := frameAgg_define hfa hdef (fun h => absurd h (hno valId ht))
    exact ⟨hfaB, (frameAgg_define_eq hdef).2.1⟩
  | root rId =>
    simp only [ht] at he
    split at he
    · obtain ⟨_, sE, wE, -, he1⟩ := exec_bind_inv he
      obtain ⟨_, sF, wF, -, hp⟩ := exec_bind_inv he1
      obtain ⟨rfl, -, -⟩ := exec_pure_inv hp
      exact ⟨hfa, rfl⟩
    · exact absurd he exec_throw_ne

private theorem frameAgg_enter {P : Program} {fuel : Nat} {fid : FuncId} {args : Array Value}
    {effects : Array (Nat × Ref)} {fr : Frame} {s s' : InterpState} {w w' : World}
    {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    (hok : aggRetOk P fuel fid = true)
    (he : (((enter P host fid args effects).run s).run).exec I w = some (.ok (.ok (fr, s'), w'))) :
    FrameAgg P fuel fr := by
  cases hfl : fuel with
  | zero => rw [hfl] at hok; simp [aggRetOk] at hok
  | succ f' =>
    rw [hfl] at hok
    unfold aggRetOk at hok
    cases hf : P.funcs[fid]? with
    | none => simp [hf] at hok
    | some fn =>
      rcases fn with ⟨fn_nm, fn_mr, fn_kd⟩
      simp only [hf] at hok
      cases hk : fn_kd with
      | intrinsic k ps rs tas => simp [hk] at hok
      | body owner proj di res body =>
        simp only [hk] at hok
        unfold enter at he
        obtain ⟨fn', s1, w1, h1, he0⟩ := exec_bind_inv he
        obtain ⟨hfn, rfl, rfl⟩ := exec_expectSome_inv h1
        rw [hf] at hfn; cases hfn
        simp only [hk] at he0
        split at he0
        · exact absurd he0 exec_throw_ne
        · obtain ⟨roots, s2, w2, h2, he1⟩ := exec_bind_inv he0
          let fr0 : Frame := {
            func := fid, body := body, block := body.entry, stmt := 0,
            env := Array.replicate body.values.size none, roots := roots, borrows := #[], pending := none,
            sessions := #[], flags := (body.drops.map (·.flags)).getD #[] }
          have hfr0 : FrameAgg P (f' + 1) fr0 := by
            refine ⟨?_, ⟨⟨fn_nm, fn_mr, fn_kd⟩, owner, proj, di, res, hf, hk⟩, ?_, ?_⟩
            · unfold aggRetOk
              rw [hf]
              simpa [hk] using hok
            · intro v x hv _
              simp [fr0, Array.getElem?_replicate] at hv
            · intro _ hm; cases hm
          obtain ⟨fr1, s3, w3, h3, he2⟩ := exec_bind_inv he1
          have hfa1 := (frameAgg_applyFlags hfr0 h3).2.2.2.2.2
          have hfold : ∀ (l : List Input) (frA : Frame) (sA : InterpState) (wA : World),
              FrameAgg P (f' + 1) frA → frA.body = body →
              ((l.foldlM (init := frA) fun fr input => do
                let ty ← match input.target with
                  | .value v => fr.valueTy v
                  | .root r => (·.ty) <$> expectSome "root" body.roots[r]?
                let v ← match input.input with
                  | .param index _ sessionCopy => do
                    let arg ← expectSome s!"{fn_nm}: no argument {index}" args[index]?
                    match arg, sessionCopy with
                    | .ref (.host .code ..), _ | .ref (.host .calldata ..), _ => pure arg
                    | .ref r, true => do
                      let .capability _ target := (← typeInfo P ty).kind | malformed "session copy of no view"
                      pure (.ref (.cell (← newCell target (some (← loadRef P host r target))) []))
                    | arg, _ => pure arg
                  | .effect provider =>
                    loadRef P host (← expectSome s!"{fn_nm}: no effect argument for provider {provider}"
                      ((effects.find? (·.1 == provider)).map (·.2))) ty
                match input.target with
                | .value value => fr.define value (← materialize P ty v)
                | .root root => do
                  let some (some (Ref.cell cell [])) := fr.roots[root]? | malformed "input root with no cell"
                  writeCell cell [] (← materialize P ty v)
                  pure fr : InterpM Fe.EVM.Env World Frame).run sA).run.exec I wA =
                some (.ok (.ok (fr, s'), w')) →
              (∀ inp ∈ l, inp ∈ body.inputs.toList) → FrameAgg P (f' + 1) fr := by
            intro l
            induction l with
            | nil =>
              intro frA sA wA hfa _ hrun _
              obtain ⟨rfl, rfl, rfl⟩ := exec_pure_inv hrun
              exact hfa
            | cons inp l ih =>
              intro frA sA wA hfa hbd hrun hmem
              rw [List.foldlM_cons] at hrun
              obtain ⟨frB, sB, wB, hstep0, hrest⟩ := exec_bind_inv hrun
              have hno : ∀ valId, inp.target = .value valId → ¬ IsAggVar P (f' + 1) frA.body valId := by
                intro valId htv hagg
                have hno' := isAggVar_noInput hagg
                simp only [noInputVal, List.all_eq_true, Array.mem_toList_iff] at hno'
                have hh := hno' inp (by simpa [hbd] using hmem inp List.mem_cons_self)
                rw [htv] at hh
                have hfalse : (InputTarget.value valId != InputTarget.value valId) = !(valId == valId) := rfl
                rw [hfalse, beq_self_eq_true] at hh; cases hh
              have hs1_ex : ∃ ty sC wC,
                  (((do
                    let v ← match inp.input with
                      | .param index _ sessionCopy => do
                        let arg ← expectSome s!"{fn_nm}: no argument {index}" args[index]?
                        match arg, sessionCopy with
                        | .ref (.host .code ..), _ | .ref (.host .calldata ..), _ => pure arg
                        | .ref r, true => do
                          let .capability _ target := (← typeInfo P ty).kind | malformed "session copy of no view"
                          pure (.ref (.cell (← newCell target (some (← loadRef P host r target))) []))
                        | arg, _ => pure arg
                      | .effect provider =>
                        loadRef P host (← expectSome s!"{fn_nm}: no effect argument for provider {provider}"
                          ((effects.find? (·.1 == provider)).map (·.2))) ty
                    match inp.target with
                    | .value value => frA.define value (← materialize P ty v)
                    | .root root => do
                      let some (some (Ref.cell cell [])) := frA.roots[root]? | malformed "input root with no cell"
                      writeCell cell [] (← materialize P ty v)
                      pure frA : InterpM Fe.EVM.Env World Frame).run sC).run).exec I wC =
                    some (.ok (.ok (frB, sB), wB)) := by
                cases htin : inp.target <;> (rw [htin] at hstep0; rcases exec_bind_inv hstep0 with ⟨ty, sC, wC, -, hs1⟩; exact ⟨ty, sC, wC, hs1⟩)
              obtain ⟨ty, sC, wC, hs1⟩ := hs1_ex
              have hfaB : FrameAgg P (f' + 1) frB ∧ frB.body = body := by
                cases hinp : inp.input with
                | param index _ sc =>
                  rw [hinp] at hs1
                  obtain ⟨arg, s1, w1, -, h1⟩ := exec_bind_inv hs1
                  cases arg with
                  | ref r =>
                    cases sc with
                    | false =>
                      cases r with
                      | host sp _ _ =>
                        cases sp <;> (try dsimp only at h1) <;>
                          (have hres := enterInputEnd_frameAgg hfa hno h1; exact ⟨hres.1, hres.2.trans hbd⟩)
                      | _ =>
                        dsimp only at h1
                        have hres := enterInputEnd_frameAgg hfa hno h1; exact ⟨hres.1, hres.2.trans hbd⟩
                    | true =>
                      cases r with
                      | host sp _ _ =>
                        cases sp <;> (try dsimp only at h1)
                        case memory | storage | transient =>
                          obtain ⟨ti, s2, w2, -, h2⟩ := exec_bind_inv h1
                          cases htk : ti.kind <;> simp only [htk] at h2
                          case capability =>
                            obtain ⟨_, s3, w3, -, h3⟩ := exec_bind_inv h2
                            obtain ⟨_, s4, w4, -, h4⟩ := exec_bind_inv h3
                            obtain ⟨v, s5, w5, -, h5⟩ := exec_bind_inv h4
                            have hres := enterInputEnd_frameAgg hfa hno h5; exact ⟨hres.1, hres.2.trans hbd⟩
                          all_goals exact absurd h2 exec_throw_ne
                        all_goals
                          (have hres := enterInputEnd_frameAgg hfa hno h1; exact ⟨hres.1, hres.2.trans hbd⟩)
                      | _ =>
                        dsimp only at h1
                        obtain ⟨ti, s2, w2, -, h2⟩ := exec_bind_inv h1
                        cases htk : ti.kind <;> simp only [htk] at h2
                        case capability =>
                          obtain ⟨_, s3, w3, -, h3⟩ := exec_bind_inv h2
                          obtain ⟨_, s4, w4, -, h4⟩ := exec_bind_inv h3
                          obtain ⟨v, s5, w5, -, h5⟩ := exec_bind_inv h4
                          have hres := enterInputEnd_frameAgg hfa hno h5; exact ⟨hres.1, hres.2.trans hbd⟩
                        all_goals exact absurd h2 exec_throw_ne
                  | _ =>
                    dsimp only at h1
                    have hres := enterInputEnd_frameAgg hfa hno h1; exact ⟨hres.1, hres.2.trans hbd⟩
                | effect provider =>
                  rw [hinp] at hs1
                  obtain ⟨_, s1, w1, -, h1⟩ := exec_bind_inv hs1
                  obtain ⟨v, s2, w2, -, h2⟩ := exec_bind_inv h1
                  have hres := enterInputEnd_frameAgg hfa hno h2; exact ⟨hres.1, hres.2.trans hbd⟩
              exact ih frB sB wB hfaB.1 hfaB.2 hrest (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
          have hfr1 := frameAgg_applyFlags hfr0 h3
          rw [← Array.foldlM_toList] at he2
          exact hfold body.inputs.toList fr1 s3 w3 hfr1.2.2.2.2.2 hfr1.2.1 he2 (fun x hx => hx)

private theorem frameAgg_return {P : Program} {fuel : Nat} {fr : Frame} {value : Option Fe.IR.Operand}
    {blk : Block} {v : Value}
    (hf : FrameAgg P fuel fr) (hb : fr.body.blocks[fr.block]? = some blk)
    (ht : blk.terminator = .return value)
    (hrv : RetVal fr value v) :
    ∃ fs, v = .agg fs := by
  cases value with
  | none =>
    simp only [RetVal] at hrv
    subst hrv
    exact ⟨#[], rfl⟩
  | some op =>
    simp only [RetVal] at hrv
    have hok := hf.1
    cases hfl : fuel with
    | zero => rw [hfl] at hok; simp [aggRetOk] at hok
    | succ f' =>
      rw [hfl] at hok
      obtain ⟨fn, ow, pr, di, res, hfn, hk⟩ := hf.2.1
      rcases fn with ⟨fn_nm, fn_mr, fn_kd⟩
      simp only at hk
      subst hk
      unfold aggRetOk at hok
      rw [hfn] at hok
      simp only [Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff] at hok
      have hblk := (hok blk (array_getElem?_mem hb)).2
      rw [ht] at hblk
      exact hf.2.2.1 op.value v hrv ⟨fr.body.values.size + 1, by simp only [hfl]; exact hblk⟩

private theorem frameAgg_jump {P : Program} {fuel : Nat} {fr fr' : Frame} {target : Successor}
    {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hf : FrameAgg P fuel fr)
    (hj : (((jump fr target : InterpM Fe.EVM.Env World Frame).run s).run).exec I w =
      some (.ok (.ok (fr', s'), w'))) :
    FrameAgg P fuel fr' ∧ fr'.pending = fr.pending ∧ fr'.body = fr.body := by
  unfold jump at hj
  obtain ⟨blk, s1, w1, h1, hj0⟩ := exec_bind_inv hj
  obtain ⟨hblk, rfl, rfl⟩ := exec_expectSome_inv h1
  by_cases hsz : blk.params.size = target.args.size
  · simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hj0
    obtain ⟨args, s2, w2, -, hj1⟩ := exec_bind_inv hj0
    obtain ⟨fr1, s3, w3, h3, hfl⟩ := exec_bind_inv hj1
    have hfold : ∀ (l : List (ValueId × Value)) (frA : Frame) (sA : InterpState) (wA : World),
        FrameAgg P fuel frA → frA.body = fr.body → frA.pending = fr.pending →
        ((l.foldlM (init := frA) fun fr (param, arg) => fr.define param arg :
          InterpM Fe.EVM.Env World Frame).run sA).run.exec I wA = some (.ok (.ok (fr1, s3), w3)) →
        (∀ p ∈ l, p.1 ∈ blk.params.toList) → FrameAgg P fuel fr1 ∧ fr1.body = fr.body ∧ fr1.pending = fr.pending := by
      intro l
      induction l with
      | nil =>
        intro frA sA wA hfa hbd hpd hrun _
        obtain ⟨rfl, rfl, rfl⟩ := exec_pure_inv hrun
        exact ⟨hfa, hbd, hpd⟩
      | cons pa l ih =>
        intro frA sA wA hfa hbd hpd hrun hmem
        rw [List.foldlM_cons] at hrun
        obtain ⟨frB, sB, wB, hdef, hrest⟩ := exec_bind_inv hrun
        have hne : ¬ IsAggVar P fuel frA.body pa.1 := by
          intro hagg
          have hno := isAggVar_noParam hagg
          simp only [noBlockParam, List.all_eq_true, Array.mem_toList_iff, Bool.not_eq_true'] at hno
          have hmemBlk : blk ∈ frA.body.blocks := by rw [hbd]; exact array_getElem?_mem hblk
          have hp := hno blk hmemBlk
          have hmem' : pa.1 ∈ blk.params := by simpa using hmem pa List.mem_cons_self
          have : blk.params.contains pa.1 = true := Array.contains_iff_mem.mpr hmem'
          rw [this] at hp; cases hp
        have hfaB := frameAgg_define hfa hdef (fun h => absurd h hne)
        have hde := frameAgg_define_eq hdef
        exact ih frB sB wB hfaB (hde.2.1 ▸ hbd) (hde.2.2.2 ▸ hpd) hrest
          (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    rw [← Array.foldlM_toList] at h3
    obtain ⟨hfa1, hbd1, hpd1⟩ := hfold (blk.params.zip args).toList fr s2 w2 hf rfl rfl h3
      (fun x hx => by
        have hx' : x ∈ blk.params.zip args := Array.mem_def.mpr hx
        obtain ⟨k, hk, hxk⟩ := Array.mem_iff_getElem.mp hx'
        simp only [Array.getElem_zip] at hxk
        rw [← hxk]
        exact Array.mem_def.mp (Array.getElem_mem _))
    have hfa2 := frameAgg_applyFlags (fr := { fr1 with block := target.block, stmt := 0, work := [] })
      ⟨hfa1.1, hfa1.2.1, hfa1.2.2.1, fun _ h => by cases h⟩ hfl
    exact ⟨hfa2.2.2.2.2.2, hfa2.2.2.2.2.1.trans hpd1, hfa2.2.1.trans hbd1⟩
  · simp only [bne_iff_ne, ne_eq, hsz, not_false_eq_true, ↓reduceIte] at hj0
    exact absurd hj0 exec_throw_ne

private theorem setRoot_eq {fr fr' : Frame} {rId : RootId} {r : Ref}
    {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hs : (((fr.setRoot rId r : InterpM Fe.EVM.Env World Frame).run s).run).exec I w =
      some (.ok (.ok (fr', s'), w'))) :
    fr'.func = fr.func ∧ fr'.body = fr.body ∧ fr'.env = fr.env ∧ fr'.work = fr.work ∧ fr'.pending = fr.pending := by
  unfold Frame.setRoot at hs
  split at hs
  · obtain ⟨rfl, -, -⟩ := exec_pure_inv hs; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact absurd hs exec_throw_ne

private theorem placeBase_eq {P : Program} {fr fr' : Frame} {place : IR.Place}
    {r : Ref} {ty : TypeId} {steps : List Step} {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hp : (((placeBase P fr place : InterpM Fe.EVM.Env World (Ref × TypeId × List Step × Frame)).run s).run).exec I w =
      some (.ok (.ok ((r, ty, steps, fr'), s'), w'))) :
    fr'.func = fr.func ∧ fr'.body = fr.body ∧ fr'.env = fr.env ∧ fr'.work = fr.work ∧ fr'.pending = fr.pending := by
  unfold placeBase at hp
  cases hbase : place.base with
  | root root =>
    simp only [hbase] at hp
    obtain ⟨info, s1, w1, -, hp⟩ := exec_bind_inv hp
    cases hfr : fr.roots[root]? with
    | none => rw [hfr] at hp; exact absurd hp exec_throw_ne
    | some opt =>
      rw [hfr] at hp
      cases opt with
      | some r0 =>
        obtain ⟨h1, -, -⟩ := exec_pure_inv hp
        cases h1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | none =>
        simp only at hp
        cases hki : info.kind <;> simp only [hki] at hp
        case temporary =>
          obtain ⟨src, s2, w2, -, hp1⟩ := exec_bind_inv hp
          obtain ⟨v, s3, w3, -, hp2⟩ := exec_bind_inv hp1
          obtain ⟨cell, s4, w4, -, hp3⟩ := exec_bind_inv hp2
          obtain ⟨fr1, s5, w5, hsr, hp4⟩ := exec_bind_inv hp3
          obtain ⟨h1, -, -⟩ := exec_pure_inv hp4
          cases h1
          exact setRoot_eq hsr
        case capabilityRepresentation =>
          obtain ⟨src, s2, w2, -, hp1⟩ := exec_bind_inv hp
          obtain ⟨v, s3, w3, -, hp2⟩ := exec_bind_inv hp1
          obtain ⟨cell, s4, w4, -, hp3⟩ := exec_bind_inv hp2
          obtain ⟨fr1, s5, w5, hsr, hp4⟩ := exec_bind_inv hp3
          obtain ⟨h1, -, -⟩ := exec_pure_inv hp4
          cases h1
          exact setRoot_eq hsr
        all_goals
          obtain ⟨src, s2, w2, ht, -⟩ := exec_bind_inv hp
          exact absurd ht exec_throw_ne
  | capabilityTarget carrier =>
    simp only [hbase] at hp
    obtain ⟨v, s1, w1, -, hp⟩ := exec_bind_inv hp
    obtain ⟨ty1, s2, w2, -, hp⟩ := exec_bind_inv hp
    obtain ⟨⟨v2, ty2, rest⟩, s3, w3, -, hp⟩ := exec_bind_inv hp
    obtain ⟨info, s4, w4, -, hp⟩ := exec_bind_inv hp
    cases hkind : info.kind <;> simp only [hkind] at hp
    case capability ck target =>
      cases hv : v2 <;> simp only [hv] at hp
      case ref r0 =>
        obtain ⟨h1, -, -⟩ := exec_pure_inv hp
        cases h1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      all_goals exact absurd hp exec_throw_ne
    all_goals exact absurd hp exec_throw_ne
  | deref pointer =>
    simp only [hbase] at hp
    obtain ⟨vp, s1, w1, -, hp⟩ := exec_bind_inv hp
    cases vp <;> simp only at hp
    case ptr addr =>
      obtain ⟨tp, s2, w2, -, hp⟩ := exec_bind_inv hp
      obtain ⟨info, s3, w3, -, hp⟩ := exec_bind_inv hp
      cases hkind : info.kind <;> simp only [hkind] at hp
      case ptr pointee space =>
        obtain ⟨h1, -, -⟩ := exec_pure_inv hp
        cases h1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      all_goals exact absurd hp exec_throw_ne
    all_goals exact absurd hp exec_throw_ne

private theorem holdBorrow_eq {fr fr' : Frame} {res : ValueId} {copy : LaneCopy}
    {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hh : (((holdBorrow fr res copy : InterpM Fe.EVM.Env World Frame).run s).run).exec I w =
      some (.ok (.ok (fr', s'), w'))) :
    fr'.func = fr.func ∧ fr'.body = fr.body ∧ fr'.env = fr.env ∧ fr'.work = fr.work ∧ fr'.pending = fr.pending := by
  unfold holdBorrow at hh
  split at hh
  · exact absurd hh exec_throw_ne
  · obtain ⟨rfl, -, -⟩ := exec_pure_inv hh; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem locateEffects_itemAgg {P : Program} {fuel : Nat} {fr fr' : Frame} {c : CallInProgress}
    {work : List Item} {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hc : ¬ IsAggVar P fuel fr.body c.result) :
    ∀ (k : Nat), c.rest.length = k →
      (((locateEffects P fr c : InterpM Fe.EVM.Env World (List Item × Frame)).run s).run).exec I w =
        some (.ok (.ok ((work, fr'), s'), w')) →
      fr'.func = fr.func ∧ fr'.body = fr.body ∧ fr'.env = fr.env ∧ fr'.work = fr.work ∧
        fr'.pending = fr.pending ∧ ∀ it ∈ work, ItemAgg P fuel fr.body it := by
  intro k
  induction k generalizing c s w with
  | zero =>
    intro hlen hl
    rw [locateEffects] at hl
    split at hl
    · split at hl
      · next next rest heq => simp [heq] at hlen
      · obtain ⟨h1, -, -⟩ := exec_pure_inv hl
        cases h1
        refine ⟨rfl, rfl, rfl, rfl, rfl, fun it hit => ?_⟩
        rcases List.mem_cons.mp hit with rfl | hit
        · intro hagg; exact absurd hagg hc
        · cases hit
    · obtain ⟨⟨r₀, ty₀, steps₀, fr₀⟩, s₁, w₁, hpb, hp⟩ := exec_bind_inv hl
      obtain ⟨h1, -, -⟩ := exec_pure_inv hp
      cases h1
      obtain ⟨e1, e2, e3, e4, e5⟩ := placeBase_eq hpb
      refine ⟨e1, e2, e3, e4, e5, fun it hit => ?_⟩
      rcases List.mem_cons.mp hit with rfl | hit
      · exact hc
      · cases hit
  | succ k ih =>
    intro hlen hl
    rw [locateEffects] at hl
    split at hl
    · split at hl
      · next passed _ _ next rest heq =>
        have hlen' : ({ c with effects := c.effects.push (c.arg.bindingIdx, passed), arg := next, rest := rest } : CallInProgress).rest.length = k := by
          simp [heq] at hlen; omega
        exact ih (by simpa using hc) hlen' hl
      · next heq => simp [heq] at hlen
    · obtain ⟨⟨r₀, ty₀, steps₀, fr₀⟩, s₁, w₁, hpb, hp⟩ := exec_bind_inv hl
      obtain ⟨h1, -, -⟩ := exec_pure_inv hp
      cases h1
      obtain ⟨e1, e2, e3, e4, e5⟩ := placeBase_eq hpb
      refine ⟨e1, e2, e3, e4, e5, fun it hit => ?_⟩
      rcases List.mem_cons.mp hit with rfl | hit
      · exact hc
      · cases hit

private theorem nextEffect_itemAgg {P : Program} {fuel : Nat} {fr fr' : Frame} {call : CallInProgress}
    {r : Ref} {copy : Option LaneCopy} {work : List Item} {s s' : InterpState} {w w' : World}
    {I : ExecutionEnv}
    (hc : ¬ IsAggVar P fuel fr.body call.result)
    (hn : (((nextEffect P fr call r copy : InterpM Fe.EVM.Env World (List Item × Frame)).run s).run).exec I w =
      some (.ok (.ok ((work, fr'), s'), w'))) :
    fr'.func = fr.func ∧ fr'.body = fr.body ∧ fr'.env = fr.env ∧ fr'.work = fr.work ∧
      fr'.pending = fr.pending ∧ ∀ it ∈ work, ItemAgg P fuel fr.body it := by
  unfold nextEffect at hn
  cases hrest : call.rest with
  | cons next rest =>
    simp only [hrest] at hn
    exact locateEffects_itemAgg (by simpa using hc) rest.length rfl hn
  | nil =>
    simp only [hrest] at hn
    obtain ⟨h1, -, -⟩ := exec_pure_inv hn
    cases h1
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun it hit => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · intro hagg; exact absurd hagg hc
    · cases hit

private theorem afterDropRead_itemAgg {P : Program} {fuel : Nat} {body : Body} {read : DropRead}
    {got : Nat ⊕ Value} {work : List Item} {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (ha : (((afterDropRead P read got : InterpM Fe.EVM.Env World (List Item)).run s).run).exec I w =
      some (.ok (.ok (work, s'), w'))) :
    ∀ it ∈ work, ItemAgg P fuel body it := by
  unfold afterDropRead at ha
  cases read with
  | check variant part =>
    obtain ⟨_, _, _, _, ha⟩ := exec_bind_inv ha
    obtain ⟨h1, -, -⟩ := exec_pure_inv ha
    cases h1
    intro it hit
    split at hit <;> [rcases List.mem_cons.mp hit with rfl | hit <;> [trivial; cases hit]; cases hit]
  | call drop =>
    cases got with
    | inl => exact absurd ha exec_throw_ne
    | inr v =>
      obtain ⟨h1, -, -⟩ := exec_pure_inv ha
      cases h1
      intro it hit
      rcases List.mem_cons.mp hit with rfl | hit
      · trivial
      · rcases List.mem_cons.mp hit with rfl | hit
        · trivial
        · cases hit
  | fields src path ty =>
    obtain ⟨tag, _, _, _, ha⟩ := exec_bind_inv ha
    obtain ⟨info, _, _, _, ha⟩ := exec_bind_inv ha
    cases hkind : info.kind <;> simp only [hkind] at ha
    case «enum» variants =>
      obtain ⟨variant, _, _, _, ha⟩ := exec_bind_inv ha
      obtain ⟨h1, -, -⟩ := exec_pure_inv ha
      cases h1
      intro it hit
      simp only [List.mem_map] at hit
      obtain ⟨_, _, rfl⟩ := hit
      trivial
    all_goals exact absurd ha exec_throw_ne

private theorem readForDrop_itemAgg {P : Program} {fuel : Nat} {fr fr' : Frame} {src : DropSrc}
    {path : List Step} {ty : TypeId} {read : DropRead} {work : List Item}
    {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hr : (((readForDrop P fr src path ty read : InterpM Fe.EVM.Env World (List Item × Frame)).run s).run).exec I w =
      some (.ok (.ok ((work, fr'), s'), w'))) :
    fr'.func = fr.func ∧ fr'.body = fr.body ∧ fr'.env = fr.env ∧ fr'.work = fr.work ∧
      fr'.pending = fr.pending ∧ ∀ it ∈ work, ItemAgg P fuel fr.body it := by
  unfold readForDrop at hr
  cases src with
  | value v =>
    obtain ⟨_, _, _, _, hr⟩ := exec_bind_inv hr
    obtain ⟨w0, s1, w1, ha, hp⟩ := exec_bind_inv hr
    obtain ⟨h1, -, -⟩ := exec_pure_inv hp
    cases h1
    exact ⟨rfl, rfl, rfl, rfl, rfl, afterDropRead_itemAgg ha⟩
  | place place =>
    obtain ⟨⟨r₀, rty₀, steps₀, fr₀⟩, s1, w1, hpb, hp⟩ := exec_bind_inv hr
    obtain ⟨h1, -, -⟩ := exec_pure_inv hp
    cases h1
    obtain ⟨e1, e2, e3, e4, e5⟩ := placeBase_eq hpb
    refine ⟨e1, e2, e3, e4, e5, fun it hit => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · trivial
    · cases hit

private theorem afterPlace_itemAgg {P : Program} {fuel : Nat} {host : Fe.Host.Host Fe.EVM.Env World} {fr fr' : Frame}
    {r : Ref} {t : Then} {work : List Item} {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (ht : ThenAgg P fuel fr.body t)
    (ha : (((afterPlace P host fr r t : InterpM Fe.EVM.Env World (List Item × Frame)).run s).run).exec I w =
      some (.ok (.ok ((work, fr'), s'), w'))) :
    fr'.func = fr.func ∧ fr'.body = fr.body ∧ fr'.env = fr.env ∧ fr'.pending = fr.pending ∧
      ∀ it ∈ work, ItemAgg P fuel fr.body it := by
  unfold afterPlace at ha
  cases t with
  | load res ty =>
    simp only at ha
    cases r with
    | entryLane sp sl off gt st' ty' path' =>
      obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv ha
      obtain ⟨h1, -, -⟩ := exec_pure_inv hp
      cases h1
      exact ⟨rfl, rfl, rfl, rfl, fun it hit => by
        rcases List.mem_cons.mp hit with rfl | hit
        · trivial
        · rcases List.mem_cons.mp hit with rfl | hit
          · exact ht
          · cases hit⟩
    | cell _ _ =>
      obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv ha
      obtain ⟨h1, -, -⟩ := exec_pure_inv hp
      cases h1
      exact ⟨rfl, rfl, rfl, rfl, fun it hit => by
        rcases List.mem_cons.mp hit with rfl | hit
        · intro hagg; exact absurd hagg ht
        · cases hit⟩
    | host _ _ _ =>
      obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv ha
      obtain ⟨h1, -, -⟩ := exec_pure_inv hp
      cases h1
      exact ⟨rfl, rfl, rfl, rfl, fun it hit => by
        rcases List.mem_cons.mp hit with rfl | hit
        · intro hagg; exact absurd hagg ht
        · cases hit⟩
  | store ty v =>
    simp only at ha
    cases r with
    | entryLane sp sl off gt st' ty' path =>
      obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv ha
      split at hp <;> obtain ⟨h1, -, -⟩ := exec_pure_inv hp <;> cases h1 <;>
        exact ⟨rfl, rfl, rfl, rfl, fun it hit => by
          rcases List.mem_cons.mp hit with rfl | hit <;>
            [trivial; rcases List.mem_cons.mp hit with rfl | hit <;>
              [trivial; rcases List.mem_cons.mp hit with rfl | hit <;> [trivial; cases hit]]]⟩
    | cell _ _ =>
      obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv ha
      obtain ⟨h1, -, -⟩ := exec_pure_inv hp
      cases h1
      exact ⟨rfl, rfl, rfl, rfl, fun it hit => by
        rcases List.mem_cons.mp hit with rfl | hit <;> [trivial; cases hit]⟩
    | host _ _ _ =>
      obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv ha
      obtain ⟨h1, -, -⟩ := exec_pure_inv hp
      cases h1
      exact ⟨rfl, rfl, rfl, rfl, fun it hit => by
        rcases List.mem_cons.mp hit with rfl | hit <;> [trivial; cases hit]⟩
  | borrow res ty isMut =>
    simp only at ha
    cases r with
    | entryLane sp sl off gt st' ty' path =>
      obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv ha
      obtain ⟨h1, -, -⟩ := exec_pure_inv hp
      cases h1
      exact ⟨rfl, rfl, rfl, rfl, fun it hit => by
        rcases List.mem_cons.mp hit with rfl | hit
        · trivial
        · rcases List.mem_cons.mp hit with rfl | hit
          · exact ht
          · cases hit⟩
    | cell _ _ =>
      simp only at ha
      split at ha
      · obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv ha
        obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv hp
        obtain ⟨fr1, s2, w2, hhb, hp'⟩ := exec_bind_inv hp
        obtain ⟨h1, -, -⟩ := exec_pure_inv hp'
        cases h1
        obtain ⟨e1, e2, e3, -, e5⟩ := holdBorrow_eq hhb
        exact ⟨e1, e2, e3, e5, fun it hit => by
          rcases List.mem_cons.mp hit with rfl | hit
          · intro hagg; exact absurd hagg ht
          · cases hit⟩
      · obtain ⟨h1, -, -⟩ := exec_pure_inv ha
        cases h1
        exact ⟨rfl, rfl, rfl, rfl, fun it hit => by
          rcases List.mem_cons.mp hit with rfl | hit
          · intro hagg; exact absurd hagg ht
          · cases hit⟩
    | host _ _ _ =>
      simp only at ha
      split at ha
      · obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv ha
        obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv hp
        obtain ⟨fr1, s2, w2, hhb, hp'⟩ := exec_bind_inv hp
        obtain ⟨h1, -, -⟩ := exec_pure_inv hp'
        cases h1
        obtain ⟨e1, e2, e3, -, e5⟩ := holdBorrow_eq hhb
        exact ⟨e1, e2, e3, e5, fun it hit => by
          rcases List.mem_cons.mp hit with rfl | hit
          · intro hagg; exact absurd hagg ht
          · cases hit⟩
      · obtain ⟨h1, -, -⟩ := exec_pure_inv ha
        cases h1
        exact ⟨rfl, rfl, rfl, rfl, fun it hit => by
          rcases List.mem_cons.mp hit with rfl | hit
          · intro hagg; exact absurd hagg ht
          · cases hit⟩
  | effect call =>
    simp only at ha
    unfold effectLocated at ha
    cases r with
    | entryLane sp sl off gt st' ty' path =>
      obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv ha
      obtain ⟨h1, -, -⟩ := exec_pure_inv hp
      cases h1
      exact ⟨rfl, rfl, rfl, rfl, fun it hit => by
        rcases List.mem_cons.mp hit with rfl | hit
        · trivial
        · rcases List.mem_cons.mp hit with rfl | hit
          · exact ht
          · cases hit⟩
    | cell _ _ =>
      simp only at ha
      split at ha
      · obtain ⟨_, _, _, _, ha⟩ := exec_bind_inv ha
        obtain ⟨_, _, _, _, ha⟩ := exec_bind_inv ha
        obtain ⟨e1, e2, e3, -, e5, hw⟩ := nextEffect_itemAgg ht ha
        exact ⟨e1, e2, e3, e5, hw⟩
      · obtain ⟨e1, e2, e3, -, e5, hw⟩ := nextEffect_itemAgg ht ha
        exact ⟨e1, e2, e3, e5, hw⟩
    | host _ _ _ =>
      simp only at ha
      split at ha
      · obtain ⟨_, _, _, _, ha⟩ := exec_bind_inv ha
        obtain ⟨_, _, _, _, ha⟩ := exec_bind_inv ha
        obtain ⟨e1, e2, e3, -, e5, hw⟩ := nextEffect_itemAgg ht ha
        exact ⟨e1, e2, e3, e5, hw⟩
      · obtain ⟨e1, e2, e3, -, e5, hw⟩ := nextEffect_itemAgg ht ha
        exact ⟨e1, e2, e3, e5, hw⟩
  | dropRead ty read =>
    simp only at ha
    cases r with
    | entryLane sp sl off gt st' ty' path =>
      cases read <;> simp only at ha <;>
        (obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv ha; obtain ⟨h1, -, -⟩ := exec_pure_inv hp; cases h1;
          exact ⟨rfl, rfl, rfl, rfl, fun it hit => by
            rcases List.mem_cons.mp hit with rfl | hit <;>
              [trivial; rcases List.mem_cons.mp hit with rfl | hit <;> [trivial; cases hit]]⟩)
    | cell _ _ =>
      cases read <;> simp only at ha <;>
        (obtain ⟨_, _, _, _, ha1⟩ := exec_bind_inv ha;
          obtain ⟨w0, s2, w2, ha2, hp⟩ := exec_bind_inv ha1;
          obtain ⟨h1, -, -⟩ := exec_pure_inv hp; cases h1;
          exact ⟨rfl, rfl, rfl, rfl, afterDropRead_itemAgg ha2⟩)
    | host _ _ _ =>
      cases read <;> simp only at ha <;>
        (obtain ⟨_, _, _, _, ha1⟩ := exec_bind_inv ha;
          obtain ⟨w0, s2, w2, ha2, hp⟩ := exec_bind_inv ha1;
          obtain ⟨h1, -, -⟩ := exec_pure_inv hp; cases h1;
          exact ⟨rfl, rfl, rfl, rfl, afterDropRead_itemAgg ha2⟩)

private theorem deliver_itemAgg {P : Program} {fuel : Nat} {host : Fe.Host.Host Fe.EVM.Env World} {fr fr' : Frame}
    {v : Value} {it : Item} {work : List Item} {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hit : ItemAgg P fuel fr.body it)
    (hd : (((deliver P host fr v it : InterpM Fe.EVM.Env World (List Item × Frame)).run s).run).exec I w =
      some (.ok (.ok ((work, fr'), s'), w'))) :
    fr'.func = fr.func ∧ fr'.body = fr.body ∧ fr'.env = fr.env ∧ fr'.pending = fr.pending ∧
      ∀ it' ∈ work, ItemAgg P fuel fr.body it' := by
  unfold deliver at hd
  cases it with
  | located entry space steps then_ =>
    simp only at hd
    cases hv : v <;> simp only [hv] at hd
    case agg loc =>
      cases hloc : loc.toList with
      | nil => rw [hloc] at hd; exact absurd hd exec_throw_ne
      | cons a l1 =>
        cases l1 with
        | nil => rw [hloc] at hd; cases a <;> dsimp only at hd <;> exact absurd hd exec_throw_ne
        | cons b l2 =>
          cases l2 with
          | cons => rw [hloc] at hd; simp only at hd; exact absurd hd exec_throw_ne
          | nil =>
            cases a <;> cases b <;> simp only [hloc] at hd
            case int.int =>
              obtain ⟨h1, -, -⟩ := exec_pure_inv hd
              cases h1
              refine ⟨rfl, rfl, rfl, rfl, fun it' hit' => ?_⟩
              rcases List.mem_cons.mp hit' with rfl | hit'
              · exact hit
              · cases hit'
            all_goals exact absurd hd exec_throw_ne
    all_goals exact absurd hd exec_throw_ne
  | got r got =>
    simp only at hd
    cases r with
    | entryLane sp sl off gt st' ty' path =>
      cases got with
      | load res =>
        obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv hd
        obtain ⟨h1, -, -⟩ := exec_pure_inv hp
        cases h1
        refine ⟨rfl, rfl, rfl, rfl, fun it' hit' => ?_⟩
        rcases List.mem_cons.mp hit' with rfl | hit'
        · intro hagg; exact absurd hagg hit
        · cases hit'
      | hold res _ isMut =>
        obtain ⟨_, _, _, _, hd⟩ := exec_bind_inv hd
        obtain ⟨_, _, _, _, hd⟩ := exec_bind_inv hd
        split at hd
        · obtain ⟨fr1, s3, w3, hhb, hp⟩ := exec_bind_inv hd
          obtain ⟨h1, -, -⟩ := exec_pure_inv hp
          cases h1
          obtain ⟨e1, e2, e3, -, e5⟩ := holdBorrow_eq hhb
          refine ⟨e1, e2, e3, e5, fun it' hit' => ?_⟩
          rcases List.mem_cons.mp hit' with rfl | hit'
          · intro hagg; exact absurd hagg hit
          · cases hit'
        · obtain ⟨h1, -, -⟩ := exec_pure_inv hd
          cases h1
          refine ⟨rfl, rfl, rfl, rfl, fun it' hit' => ?_⟩
          rcases List.mem_cons.mp hit' with rfl | hit'
          · intro hagg; exact absurd hagg hit
          · cases hit'
      | effect call _ =>
        obtain ⟨_, _, _, _, hd⟩ := exec_bind_inv hd
        obtain ⟨_, _, _, _, hd⟩ := exec_bind_inv hd
        obtain ⟨e1, e2, e3, -, e5, hw⟩ := nextEffect_itemAgg hit hd
        exact ⟨e1, e2, e3, e5, hw⟩
      | dropRead read =>
        obtain ⟨_, _, _, _, hd⟩ := exec_bind_inv hd
        obtain ⟨w0, s2, w2, ha, hp⟩ := exec_bind_inv hd
        obtain ⟨h1, -, -⟩ := exec_pure_inv hp
        cases h1
        exact ⟨rfl, rfl, rfl, rfl, afterDropRead_itemAgg ha⟩
      | write x =>
        obtain ⟨_, _, _, _, hd⟩ := exec_bind_inv hd
        obtain ⟨_, _, _, _, hd⟩ := exec_bind_inv hd
        obtain ⟨h1, -, -⟩ := exec_pure_inv hd
        cases h1
        refine ⟨rfl, rfl, rfl, rfl, fun it' hit' => ?_⟩
        rcases List.mem_cons.mp hit' with rfl | hit' <;>
          [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
    | cell _ _ => exact absurd hd exec_throw_ne
    | host _ _ _ => exact absurd hd exec_throw_ne
  | setWord space slot =>
    simp only at hd
    cases v with
    | int word =>
      simp only at hd
      obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv hd
      obtain ⟨h1, -, -⟩ := exec_pure_inv hp
      cases h1
      exact ⟨rfl, rfl, rfl, rfl, fun _ h => by cases h⟩
    | _ => simp only at hd; exact absurd hd exec_throw_ne
  | dropped =>
    obtain ⟨h1, -, -⟩ := exec_pure_inv hd
    cases h1
    exact ⟨rfl, rfl, rfl, rfl, fun _ h => by cases h⟩
  | _ => exact absurd hd exec_throw_ne

private theorem evalExpr_agg {P : Program} {fuel : Nat} {host : Fe.Host.Host Fe.EVM.Env World} {fr fr' : Frame}
    {e : Expr} {x : Value} {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hf : FrameAgg P fuel fr)
    (he : (((evalExpr P host fr e : InterpM Fe.EVM.Env World (Value × Frame)).run s).run).exec I w =
      some (.ok (.ok ((x, fr'), s'), w')))
    (hkind : (∃ ty fs, e = .aggregateMake ty fs) ∨ (∃ src, e = .forward src ∧ IsAggVar P fuel fr.body src.value)) :
    fr' = fr ∧ ∃ fs, x = .agg fs := by
  rcases hkind with ⟨ty, fs, rfl⟩ | ⟨src, rfl, hsrc⟩
  · unfold evalExpr at he
    obtain ⟨vals, s1, w1, -, hp⟩ := exec_bind_inv he
    obtain ⟨h1, -, -⟩ := exec_pure_inv hp
    cases h1
    exact ⟨rfl, vals, rfl⟩
  · unfold evalExpr at he
    simp only at he
    obtain ⟨v, s1, w1, hv, hp⟩ := exec_bind_inv he
    obtain ⟨h1, -, -⟩ := exec_pure_inv hp
    cases h1
    unfold Frame.value at hv
    cases hfv : fr.env[src.value]? with
    | none => rw [hfv] at hv; exact absurd hv exec_throw_ne
    | some opt =>
      rw [hfv] at hv
      cases opt with
      | none => exact absurd hv exec_throw_ne
      | some v' =>
        obtain ⟨heqv, -, -⟩ := exec_pure_inv hv
        subst heqv
        exact ⟨rfl, hf.2.2.1 src.value _ hfv hsrc⟩

private theorem evalExpr_fr_eq {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {fr fr' : Frame}
    {e : Expr} {x : Value} {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (he : (((evalExpr P host fr e : InterpM Fe.EVM.Env World (Value × Frame)).run s).run).exec I w =
      some (.ok (.ok ((x, fr'), s'), w'))) :
    fr' = fr := by
  cases e with
  | forward _ | structuralRepack _ _ =>
    unfold evalExpr at he; simp only at he
    obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv he
    obtain ⟨h1, -, -⟩ := exec_pure_inv hp; cases h1; rfl
  | projectValue _ _ =>
    unfold evalExpr at he; simp only at he
    obtain ⟨_, _, _, _, hp1⟩ := exec_bind_inv he
    obtain ⟨_, _, _, _, hp2⟩ := exec_bind_inv hp1
    obtain ⟨h1, -, -⟩ := exec_pure_inv hp2; cases h1; rfl
  | getEnumTag _ | isEnumVariant _ _ | aggregateMake _ _ | enumMake _ _ _ =>
    unfold evalExpr at he; simp only at he
    obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv he
    obtain ⟨h1, -, -⟩ := exec_pure_inv hp; cases h1; rfl
  | load _ _ | borrow _ _ _ | makeView _ _ | call _ _ _ _ =>
    unfold evalExpr at he; simp only at he; exact absurd he exec_throw_ne
  | const c =>
    unfold evalExpr at he; simp only at he
    cases c with
    | value _ | description _ | evidence _ =>
      obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv he
      obtain ⟨h1, -, -⟩ := exec_pure_inv hp; cases h1; rfl
    | ref _ _ opt =>
      cases opt with
      | some _ =>
        obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv he
        obtain ⟨h1, -, -⟩ := exec_pure_inv hp; cases h1; rfl
      | none => exact absurd he exec_throw_ne
    | _ => exact absurd he exec_throw_ne
  | unary _ _ =>
    unfold evalExpr at he; simp only at he
    obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv he
    obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv hp
    obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv hp
    obtain ⟨h1, -, -⟩ := exec_pure_inv hp; cases h1; rfl
  | binary _ _ _ =>
    unfold evalExpr at he; simp only at he
    obtain ⟨_, _, _, _, hp1⟩ := exec_bind_inv he
    obtain ⟨_, _, _, _, hp2⟩ := exec_bind_inv hp1
    obtain ⟨_, _, _, _, hp3⟩ := exec_bind_inv hp2
    obtain ⟨_, _, _, _, hp4⟩ := exec_bind_inv hp3
    obtain ⟨h1, -, -⟩ := exec_pure_inv hp4; cases h1; rfl
  | scalarCast _ _ =>
    unfold evalExpr at he; simp only at he
    obtain ⟨_, _, _, _, hp1⟩ := exec_bind_inv he
    obtain ⟨_, _, _, _, hp2⟩ := exec_bind_inv hp1
    obtain ⟨_, _, _, _, hp3⟩ := exec_bind_inv hp2
    obtain ⟨h1, -, -⟩ := exec_pure_inv hp3; cases h1; rfl
  | pointerCast _ _ =>
    unfold evalExpr at he; simp only at he
    obtain ⟨_, _, _, _, hp1⟩ := exec_bind_inv he
    obtain ⟨_, _, _, _, hp2⟩ := exec_bind_inv hp1
    split at hp2
    · obtain ⟨h1, -, -⟩ := exec_pure_inv hp2; cases h1; rfl
    · obtain ⟨h1, -, -⟩ := exec_pure_inv hp2; cases h1; rfl
    · obtain ⟨h1, -, -⟩ := exec_pure_inv hp2; cases h1; rfl
    · exact absurd hp2 exec_throw_ne
  | arrayRepeat _ _ =>
    unfold evalExpr at he; simp only at he
    obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv he
    split at hp
    · obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv hp
      obtain ⟨h1, -, -⟩ := exec_pure_inv hp; cases h1; rfl
    · exact absurd hp exec_throw_ne
  | codeRegionRef _ =>
    unfold evalExpr at he; simp only at he
    obtain ⟨h1, -, -⟩ := exec_pure_inv he; cases h1; rfl
  | codeRegionOffset reg | codeRegionLen reg =>
    unfold evalExpr at he; simp only at he
    cases reg with
    | resolved r =>
      cases r with
      | manualContractRoot nm =>
        cases nm with
        | some _ =>
          obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv he
          split at hp
          · obtain ⟨_, _, _, _, hp⟩ := exec_bind_inv hp
            obtain ⟨h1, -, -⟩ := exec_pure_inv hp; cases h1; rfl
          · exact absurd hp exec_throw_ne
        | none => exact absurd he exec_throw_ne

private theorem exec_retVal_inv {fr : Frame} {value : Option Fe.IR.Operand} {v : Value}
    {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (hv : (((match value with | some op => fr.value op.value | none => pure unitValue :
      InterpM Fe.EVM.Env World Value).run s).run).exec I w = some (.ok (.ok (v, s'), w'))) :
    RetVal fr value v := by
  cases value with
  | none => obtain ⟨rfl, -, -⟩ := exec_pure_inv hv; rfl
  | some op =>
    simp only [Frame.value] at hv
    cases hfv : fr.env[op.value]? with
    | none => rw [hfv] at hv; exact absurd hv exec_throw_ne
    | some opt =>
      rw [hfv] at hv
      cases opt with
      | none => exact absurd hv exec_throw_ne
      | some x => obtain ⟨rfl, -, -⟩ := exec_pure_inv hv; exact hfv

private theorem halt_exec_false {host : Fe.Host.Host Fe.EVM.Env World} {data : ByteArray}
    {destruct : Option Nat} {α : Type} {x : α} {s s' : InterpState} {w w' : World} {I : ExecutionEnv}
    (h : (((halt host data destruct : InterpM Fe.EVM.Env World α).run s).run).exec I w =
      some (.ok (.ok (x, s'), w'))) : False := by
  unfold halt at h
  cases hd : destruct with
  | none => rw [hd] at h; simp only [exec_liftHost] at h; simp at h
  | some ben =>
    rw [hd] at h; dsimp only at h
    obtain ⟨sd, s1, w1, -, h1⟩ := exec_bind_inv h
    split at h1
    · obtain ⟨_, _, _, ht, _⟩ := exec_bind_inv h1
      exact absurd ht exec_throw_ne
    · simp only [exec_liftHost] at h1; simp at h1

private theorem step_evalExpr_agg {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {m' : Machine} {fr : Frame} {rest : List Frame} {blk : Block} {stmt : Statement}
    {result : ValueId} {e_o : Expr} {tags : List (Option Nat)}
    {s1 s' : InterpState} {w1 w' : World}
    (hs : StackAgg P (fr :: rest) tags)
    (hblk : fr.body.blocks[fr.block]? = some blk) (hst_at : blk.statements[fr.stmt]? = some stmt)
    (hsk : stmt.kind = .define result e_o)
    (hnc : ∀ sp callee args effs, e_o ≠ .call sp callee args effs)
    (hes : (((do
        let __x ← evalExpr P host fr e_o
        let fr2 ← __x.2.define result __x.1
        let fr3 ← fr2.next
        pure { frames := fr3 :: rest } :
        InterpM Fe.EVM.Env World Machine).run s1).run).exec I w1 = some (.ok (.ok (m', s'), w'))) :
    ∃ tags', StackAgg P m'.frames tags' := by
  obtain ⟨⟨v, fr1⟩, s3, w3, hev, hes1⟩ := exec_bind_inv hes
  obtain ⟨fr2, s4, w4, hd, hes2⟩ := exec_bind_inv hes1
  obtain ⟨fr3, s5, w5, hn, hp1⟩ := exec_bind_inv hes2
  obtain ⟨h1, -, -⟩ := exec_pure_inv hp1
  cases h1
  have hfreq := evalExpr_fr_eq hev
  subst hfreq
  rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
  · have hx : IsAggVar P fuel fr1.body result → ∃ fs, v = .agg fs := by
      intro hagg
      rcases isAggVar_stmt hagg (array_getElem?_mem hblk) (array_getElem?_mem hst_at) hsk with
        ⟨ty, fs, heq⟩ | ⟨src, heq, hsrc⟩ | ⟨sp, g, args, heq, _⟩
      · exact (evalExpr_agg hfa (by simpa [heq] using hev) (.inl ⟨ty, fs, rfl⟩)).2
      · exact (evalExpr_agg hfa (by simpa [heq] using hev) (.inr ⟨src, rfl, by cases heq; exact hsrc⟩)).2
      · exact absurd heq (hnc sp g args #[])
    exact ⟨_, .base (frameAgg_next (frameAgg_define hfa hd hx) hn).1⟩
  · cases t with
    | none => exact ⟨none :: tc :: ts, .push hrest trivial hpend⟩
    | some fuel =>
      have hx : IsAggVar P fuel fr1.body result → ∃ fs, v = .agg fs := by
        intro hagg
        rcases isAggVar_stmt hagg (array_getElem?_mem hblk) (array_getElem?_mem hst_at) hsk with
          ⟨ty, fs, heq⟩ | ⟨src, heq, hsrc⟩ | ⟨sp, g, args, heq, _⟩
        · exact (evalExpr_agg hfr (by simpa [heq] using hev) (.inl ⟨ty, fs, rfl⟩)).2
        · exact (evalExpr_agg hfr (by simpa [heq] using hev) (.inr ⟨src, rfl, by cases heq; exact hsrc⟩)).2
        · exact absurd heq (hnc sp g args #[])
      have hfn := frameAgg_next (frameAgg_define hfr hd hx) hn
      exact ⟨some fuel :: tc :: ts, .push hrest hfn.1 hpend⟩

private theorem stackAgg_step {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {m m' : Machine} {s s' : InterpState} {w w' : World} {tags : List (Option Nat)}
    (hs : StackAgg P m.frames tags) (hst : StepTo P host I m s w m' s' w') :
    ∃ tags', StackAgg P m'.frames tags' := by
  unfold StepTo Sem.step at hst
  cases hm : m.frames with
  | nil => rw [hm] at hs; cases hs
  | cons fr rest =>
    rw [hm] at hs hst
    simp only at hst
    obtain ⟨blk, s1, w1, h1, hst1⟩ := exec_bind_inv hst
    obtain ⟨hblk, rfl, rfl⟩ := exec_expectSome_inv h1
    cases hw : fr.work with
    | cons it items =>
      rw [hw] at hst1
      dsimp only at hst1
      obtain ⟨r, hsw, hsum⟩ := exec_map_inv hst1
      cases hsum
      unfold stepWork at hsw
      cases it with
      | walk r0 ty0 steps0 then0 =>
        simp only at hsw
        obtain ⟨⟨r1, ty1, steps1⟩, s3, w3, -, hsw⟩ := exec_bind_inv hsw
        cases hsteps : steps1 with
        | cons stp more =>
          cases stp with
          | entry key =>
            simp only [hsteps] at hsw
            obtain ⟨entry, s4, w4, -, hsw⟩ := exec_bind_inv hsw
            cases hr1 : r1 with
            | host space slot _ =>
              simp only [hr1] at hsw
              obtain ⟨kv, s5, w5, -, hsw⟩ := exec_bind_inv hsw
              obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
              cases hmp
              rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
              · refine ⟨_, .base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' => ?_⟩⟩
                rcases List.mem_cons.mp hit' with rfl | hit'
                · trivial
                · rcases List.mem_cons.mp hit' with rfl | hit'
                  · exact hfa.2.2.2 (.walk r0 ty0 steps0 then0) (by rw [hw]; exact List.mem_cons_self)
                  · exact hfa.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hit')
              · cases t with
                | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
                | some fuel =>
                  refine ⟨some fuel :: tc :: ts, .push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
                  rcases List.mem_cons.mp hit' with rfl | hit'
                  · trivial
                  · rcases List.mem_cons.mp hit' with rfl | hit'
                    · exact hfr.2.2.2 (.walk r0 ty0 steps0 then0) (by rw [hw]; exact List.mem_cons_self)
                    · exact hfr.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hit')
            | _ => simp only [hr1] at hsw; exact absurd hsw exec_throw_ne
          | _ =>
            simp only [hsteps] at hsw
            obtain ⟨⟨work1, fr1⟩, s4, w4, hap, hsw⟩ := exec_bind_inv hsw
            obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
            cases hmp
            rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
            · have hit0 := hfa.2.2.2 (.walk r0 ty0 steps0 then0) (by rw [hw]; exact List.mem_cons_self)
              obtain ⟨e1, e2, e3, -, hwk⟩ := afterPlace_itemAgg hit0 hap
              refine ⟨_, .base ⟨e1 ▸ hfa.1, ?_, e2 ▸ e3 ▸ hfa.2.2.1, fun it' hit' => ?_⟩⟩
              · obtain ⟨fn, ow, pr, di, res, hfn, hk⟩ := hfa.2.1
                exact ⟨fn, ow, pr, di, res, e1 ▸ hfn, e2 ▸ hk⟩
              · rcases List.mem_append.mp hit' with hm1 | hm2
                · exact e2 ▸ hwk it' hm1
                · exact e2 ▸ hfa.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hm2)
            · cases t with
              | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
              | some fuel =>
                have hit0 := hfr.2.2.2 (.walk r0 ty0 steps0 then0) (by rw [hw]; exact List.mem_cons_self)
                obtain ⟨e1, e2, e3, e5, hwk⟩ := afterPlace_itemAgg hit0 hap
                refine ⟨some fuel :: tc :: ts, .push hrest ⟨e1 ▸ hfr.1, ?_, e2 ▸ e3 ▸ hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
                · obtain ⟨fn, ow, pr, di, res, hfn, hk⟩ := hfr.2.1
                  exact ⟨fn, ow, pr, di, res, e1 ▸ hfn, e2 ▸ hk⟩
                · rcases List.mem_append.mp hit' with hm1 | hm2
                  · exact e2 ▸ hwk it' hm1
                  · exact e2 ▸ hfr.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hm2)
        | nil =>
          simp only [hsteps] at hsw
          obtain ⟨⟨work1, fr1⟩, s4, w4, hap, hsw⟩ := exec_bind_inv hsw
          obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
          cases hmp
          rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
          ·
            have hit0 := hfa.2.2.2 (.walk r0 ty0 steps0 then0) (by rw [hw]; exact List.mem_cons_self)
            obtain ⟨e1, e2, e3, -, hwk⟩ := afterPlace_itemAgg hit0 hap
            refine ⟨_, .base ⟨e1 ▸ hfa.1, ?_, e2 ▸ e3 ▸ hfa.2.2.1, fun it' hit' => ?_⟩⟩
            · obtain ⟨fn, ow, pr, di, res, hfn, hk⟩ := hfa.2.1
              exact ⟨fn, ow, pr, di, res, e1 ▸ hfn, e2 ▸ hk⟩
            · rcases List.mem_append.mp hit' with hm1 | hm2
              · exact e2 ▸ hwk it' hm1
              · exact e2 ▸ hfa.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hm2)
          · cases t with
            | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
            | some fuel =>
              have hit0 := hfr.2.2.2 (.walk r0 ty0 steps0 then0) (by rw [hw]; exact List.mem_cons_self)
              obtain ⟨e1, e2, e3, -, hwk⟩ := afterPlace_itemAgg hit0 hap
              refine ⟨some fuel :: tc :: ts, .push hrest ⟨e1 ▸ hfr.1, ?_, e2 ▸ e3 ▸ hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
              · obtain ⟨fn, ow, pr, di, res, hfn, hk⟩ := hfr.2.1
                exact ⟨fn, ow, pr, di, res, e1 ▸ hfn, e2 ▸ hk⟩
              · rcases List.mem_append.mp hit' with hm1 | hm2
                · exact e2 ▸ hwk it' hm1
                · exact e2 ▸ hfr.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hm2)
      | call func args =>
        simp only at hsw
        obtain ⟨fn, s3, w3, -, hsw⟩ := exec_bind_inv hsw
        cases hfk : fn.kind with
        | intrinsic kind params resTy tyArgs =>
          simp only [hfk] at hsw
          obtain ⟨v, s4, w4, -, hsw⟩ := exec_bind_inv hsw
          cases items with
          | nil => exact absurd hsw exec_throw_ne
          | cons item0 items' =>
            obtain ⟨⟨work1, fr1⟩, s5, w5, hdel, hsw⟩ := exec_bind_inv hsw
            obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
            cases hmp
            rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
            ·
              have hit0 := hfa.2.2.2 item0 (by rw [hw]; exact List.mem_cons_of_mem _ List.mem_cons_self)
              obtain ⟨e1, e2, e3, -, hwk⟩ := deliver_itemAgg hit0 hdel
              refine ⟨_, .base ⟨e1 ▸ hfa.1, ?_, e2 ▸ e3 ▸ hfa.2.2.1, fun it' hit' => ?_⟩⟩
              · obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hfa.2.1
                exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
              · rcases List.mem_append.mp hit' with hm1 | hm2
                · exact e2 ▸ hwk it' hm1
                · exact e2 ▸ hfa.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
            ·
              cases t with
              | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
              | some fuel =>
                have hit0 := hfr.2.2.2 item0 (by rw [hw]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                obtain ⟨e1, e2, e3, -, hwk⟩ := deliver_itemAgg hit0 hdel
                refine ⟨some fuel :: tc :: ts, .push hrest ⟨e1 ▸ hfr.1, ?_, e2 ▸ e3 ▸ hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
                · obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hfr.2.1
                  exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
                · rcases List.mem_append.mp hit' with hm1 | hm2
                  · exact e2 ▸ hwk it' hm1
                  · exact e2 ▸ hfr.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2))
        | body ow pr di rs bd =>
          simp only [hfk] at hsw
          obtain ⟨callee, s4, w4, -, hsw⟩ := exec_bind_inv hsw
          obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
          cases hmp
          rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
          ·
            exact ⟨[none, some fuel], .push (.base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' =>
              hfa.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hit')⟩) trivial (fun _ _ => trivial)⟩
          · cases t with
            | none => exact ⟨none :: none :: tc :: ts, .push (.push hrest trivial (by simpa using hpend)) trivial (fun _ h => by cases h)⟩
            | some fuel =>
              exact ⟨none :: some fuel :: tc :: ts, .push (.push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun it' hit' =>
                hfr.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hit')⟩ (by simpa using hpend)) trivial (fun _ _ => trivial)⟩
      | invoke result func args effects copies =>
        simp only at hsw
        obtain ⟨callee, s3, w3, hec, hsw⟩ := exec_bind_inv hsw
        obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
        cases hmp
        rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
        ·
          have hit0 := hfa.2.2.2 (.invoke result func args effects copies) (by rw [hw]; exact List.mem_cons_self)
          by_cases hagg : IsAggVar P fuel fr.body result
          · obtain ⟨f', rfl, hok⟩ := hit0 hagg
            exact ⟨some f' :: some (f' + 1) :: [],
              .push (.base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun _ h => by cases h⟩) (frameAgg_enter hok hec)
                (fun _ heq => by cases heq; intro _; exact ⟨f', rfl⟩)⟩
          · exact ⟨[none, some fuel], .push (.base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun _ h => by cases h⟩) trivial
                (fun _ heq => by cases heq; intro ha; exact absurd ha hagg)⟩
        ·
          cases t with
          | none =>
            exact ⟨none :: none :: tc :: ts,
              .push (.push hrest trivial (by simpa using hpend)) trivial (fun _ h => by cases h)⟩
          | some fuel =>
            have hit0 := hfr.2.2.2 (.invoke result func args effects copies) (by rw [hw]; exact List.mem_cons_self)
            by_cases hagg : IsAggVar P fuel fr.body result
            · obtain ⟨f', rfl, hok⟩ := hit0 hagg
              exact ⟨some f' :: some (f' + 1) :: tc :: ts,
                .push (.push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun _ h => by cases h⟩ (by simpa using hpend))
                  (frameAgg_enter hok hec) (fun _ heq => by cases heq; intro _; exact ⟨f', rfl⟩)⟩
            · exact ⟨none :: some fuel :: tc :: ts,
                .push (.push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun _ h => by cases h⟩ (by simpa using hpend))
                  trivial (fun _ heq => by cases heq; intro ha; exact absurd ha hagg)⟩
      | storeBacks cs =>
        cases cs with
        | nil =>
          obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
          cases hmp
          rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
          · exact ⟨_, .base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' => hfa.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hit')⟩⟩
          · cases t with
            | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
            | some fuel => exact ⟨some fuel :: tc :: ts, .push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun it' hit' => hfr.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hit')⟩ (by simpa using hpend)⟩
        | cons copy copies =>
          obtain ⟨work1, s3, w3, hsbi, hsw⟩ := exec_bind_inv hsw
          obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
          cases hmp
          have hsb : ∀ it' ∈ work1, ∀ fuel, ItemAgg P fuel fr.body it' := by
            intro it' hit' fuel
            unfold storeBackItems at hsbi
            obtain ⟨_, _, _, _, hsbi⟩ := exec_bind_inv hsbi
            cases hcl : copy.loc <;> simp only [hcl] at hsbi
            case entryLane sp sl off gt st' ty' path =>
              obtain ⟨_, _, _, _, hsbi⟩ := exec_bind_inv hsbi
              obtain ⟨h1, -, -⟩ := exec_pure_inv hsbi
              cases h1
              rcases List.mem_cons.mp hit' with rfl | hit' <;>
                [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
            all_goals
              obtain ⟨_, _, _, _, hsbi⟩ := exec_bind_inv hsbi
              obtain ⟨h1, -, -⟩ := exec_pure_inv hsbi
              cases h1; cases hit'
          rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
          ·
            refine ⟨_, .base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' => ?_⟩⟩
            rcases List.mem_append.mp hit' with hm1 | hm2
            · exact hsb it' hm1 _
            · rcases List.mem_cons.mp hm2 with rfl | hm2 <;> [trivial; rcases List.mem_cons.mp hm2 with rfl | hm2 <;> [trivial; exact hfa.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hm2)]]
          · cases t with
            | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
            | some fuel =>
              refine ⟨some fuel :: tc :: ts, .push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
              rcases List.mem_append.mp hit' with hm1 | hm2
              · exact hsb it' hm1 fuel
              · rcases List.mem_cons.mp hm2 with rfl | hm2 <;> [trivial; rcases List.mem_cons.mp hm2 with rfl | hm2 <;> [trivial; exact hfr.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hm2)]]
      | release _ =>
        obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
        cases hmp
        rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
        · exact ⟨_, .base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' => hfa.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hit')⟩⟩
        ·
          cases t with
          | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
          | some fuel => exact ⟨some fuel :: tc :: ts, .push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun it' hit' => hfr.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hit')⟩ (by simpa using hpend)⟩
      | dropParts src ty parts fw =>
        cases parts with
        | nil =>
          obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
          cases hmp
          rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
          · exact ⟨_, .base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' => hfa.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hit')⟩⟩
          · cases t with
            | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
            | some fuel => exact ⟨some fuel :: tc :: ts, .push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun it' hit' => hfr.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hit')⟩ (by simpa using hpend)⟩
        | cons part parts' =>
          obtain ⟨_, _, _, _, hsw⟩ := exec_bind_inv hsw
          obtain ⟨_, _, _, _, hsw⟩ := exec_bind_inv hsw
          obtain ⟨_, _, _, _, hsw⟩ := exec_bind_inv hsw
          obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
          cases hmp
          rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
          ·
            refine ⟨_, .base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' => ?_⟩⟩
            rcases List.mem_append.mp hit' with hm1 | hm2
            · split at hm1 <;> [rcases List.mem_cons.mp hm1 with rfl | hm1 <;> [trivial; cases hm1]; cases hm1]
            · rcases List.mem_cons.mp hm2 with rfl | hm2 <;> [trivial; exact hfa.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hm2)]
          · cases t with
            | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
            | some fuel =>
              refine ⟨some fuel :: tc :: ts, .push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
              rcases List.mem_append.mp hit' with hm1 | hm2
              · split at hm1 <;> [rcases List.mem_cons.mp hm1 with rfl | hm1 <;> [trivial; cases hm1]; cases hm1]
              · rcases List.mem_cons.mp hm2 with rfl | hm2 <;> [trivial; exact hfr.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hm2)]
      | dropPart part =>
        cases hchk : part.checks with
        | nil =>
          simp only [hchk] at hsw
          obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
          cases hmp
          rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
          ·
            refine ⟨_, .base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' => ?_⟩⟩
            rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; exact hfa.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hit')]
          · cases t with
            | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
            | some fuel =>
              refine ⟨some fuel :: tc :: ts, .push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
              rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; exact hfr.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hit')]
        | cons ck cks =>
          simp only [hchk] at hsw
          obtain ⟨⟨work1, fr1⟩, s3, w3, hrd, hsw⟩ := exec_bind_inv hsw
          obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
          cases hmp
          rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
          ·
            obtain ⟨e1, e2, e3, -, -, hwk⟩ := readForDrop_itemAgg hrd
            refine ⟨_, .base ⟨e1 ▸ hfa.1, ?_, e2 ▸ e3 ▸ hfa.2.2.1, fun it' hit' => ?_⟩⟩
            · obtain ⟨fn, ow, pr, di, res, hfn, hk⟩ := hfa.2.1
              exact ⟨fn, ow, pr, di, res, e1 ▸ hfn, e2 ▸ hk⟩
            · rcases List.mem_append.mp hit' with hm1 | hm2 <;> [exact e2 ▸ hwk it' hm1; exact e2 ▸ hfa.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hm2)]
          · cases t with
            | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
            | some fuel =>
              obtain ⟨e1, e2, e3, -, -, hwk⟩ := readForDrop_itemAgg hrd
              refine ⟨some fuel :: tc :: ts, .push hrest ⟨e1 ▸ hfr.1, ?_, e2 ▸ e3 ▸ hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
              · obtain ⟨fn, ow, pr, di, res, hfn, hk⟩ := hfr.2.1
                exact ⟨fn, ow, pr, di, res, e1 ▸ hfn, e2 ▸ hk⟩
              · rcases List.mem_append.mp hit' with hm1 | hm2 <;> [exact e2 ▸ hwk it' hm1; exact e2 ▸ hfr.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hm2)]
      | destroy src path ty fw =>
        simp only at hsw
        obtain ⟨info, s3, w3, -, hsw⟩ := exec_bind_inv hsw
        have hdes : ∃ (fr1 : Frame) (work1 : List Item), m' = { m with frames := { fr1 with work := work1 ++ items } :: rest } ∧
            fr1.func = fr.func ∧ fr1.body = fr.body ∧ fr1.env = fr.env ∧ fr1.pending = fr.pending ∧
            ∀ fuel it', it' ∈ work1 → ItemAgg P fuel fr.body it' := by
          by_cases hdg : (!fw && !info.dropGlue) = true
          · simp only [hdg, ↓reduceIte] at hsw
            obtain ⟨⟨w1, f1⟩, _, _, hp0, hsw⟩ := exec_bind_inv hsw
            obtain ⟨h0, -, -⟩ := exec_pure_inv hp0; cases h0
            obtain ⟨h1, -, -⟩ := exec_pure_inv hsw; cases h1
            exact ⟨fr, [], rfl, rfl, rfl, rfl, rfl, fun _ _ h => by cases h⟩
          · simp only [hdg, Bool.false_eq_true, ↓reduceIte] at hsw
            cases hdi : info.dropImpl <;> cases hfw : fw <;> simp only [hdi, hfw] at hsw
            case some.false =>
              obtain ⟨⟨work1, fr1⟩, _, _, hrf, hsw⟩ := exec_bind_inv hsw
              obtain ⟨h1, -, -⟩ := exec_pure_inv hsw; cases h1
              obtain ⟨e1, e2, e3, -, e5, -⟩ := readForDrop_itemAgg (fuel := 0) hrf
              exact ⟨fr1, work1, rfl, e1, e2, e3, e5, fun fuel => (readForDrop_itemAgg hrf).2.2.2.2.2⟩
            all_goals
              cases hkd : info.kind <;> simp only [hkd] at hsw
              case «enum» =>
                obtain ⟨⟨work1, fr1⟩, _, _, hrf, hsw⟩ := exec_bind_inv hsw
                obtain ⟨h1, -, -⟩ := exec_pure_inv hsw; cases h1
                obtain ⟨e1, e2, e3, -, e5, -⟩ := readForDrop_itemAgg (fuel := 0) hrf
                exact ⟨fr1, work1, rfl, e1, e2, e3, e5, fun fuel => (readForDrop_itemAgg hrf).2.2.2.2.2⟩
              case array =>
                obtain ⟨⟨w1, f1⟩, _, _, hp0, hsw⟩ := exec_bind_inv hsw
                obtain ⟨h0, -, -⟩ := exec_pure_inv hp0; cases h0
                obtain ⟨h1, -, -⟩ := exec_pure_inv hsw; cases h1
                exact ⟨fr, _, rfl, rfl, rfl, rfl, rfl, fun _ _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; trivial⟩
              all_goals
                obtain ⟨tys, _, _, _, hsw⟩ := exec_bind_inv hsw
                obtain ⟨⟨w1, f1⟩, _, _, hp0, hsw⟩ := exec_bind_inv hsw
                obtain ⟨h0, -, -⟩ := exec_pure_inv hp0; cases h0
                obtain ⟨h1, -, -⟩ := exec_pure_inv hsw; cases h1
                exact ⟨fr, _, rfl, rfl, rfl, rfl, rfl, fun _ _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; trivial⟩
        obtain ⟨fr1, work1, rfl, e1, e2, e3, e5, hdes⟩ := hdes
        rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
        ·
          refine ⟨_, .base ⟨e1 ▸ hfa.1, ?_, e2 ▸ e3 ▸ hfa.2.2.1, fun it' hit' => ?_⟩⟩
          · obtain ⟨fn, ow, pr, di, res, hfn, hk⟩ := hfa.2.1
            exact ⟨fn, ow, pr, di, res, e1 ▸ hfn, e2 ▸ hk⟩
          · rcases List.mem_append.mp hit' with hm1 | hm2 <;> [exact e2 ▸ hdes _ it' hm1; exact e2 ▸ hfa.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hm2)]
        ·
          cases t with
          | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
          | some fuel =>
            refine ⟨some fuel :: tc :: ts, .push hrest ⟨e1 ▸ hfr.1, ?_, e2 ▸ e3 ▸ hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
            · obtain ⟨fn, ow, pr, di, res, hfn, hk⟩ := hfr.2.1
              exact ⟨fn, ow, pr, di, res, e1 ▸ hfn, e2 ▸ hk⟩
            · rcases List.mem_append.mp hit' with hm1 | hm2 <;> [exact e2 ▸ hdes fuel it' hm1; exact e2 ▸ hfr.2.2.2 it' (by rw [hw]; exact List.mem_cons_of_mem _ hm2)]
      | define result v =>
        simp only at hsw
        obtain ⟨fr1, s3, w3, hd, hsw⟩ := exec_bind_inv hsw
        obtain ⟨fr2, s4, w4, hn, hsw⟩ := exec_bind_inv hsw
        obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
        cases hmp
        rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
        ·
          have hit0 := hfa.2.2.2 (.define result v) (by rw [hw]; exact List.mem_cons_self)
          exact ⟨_, .base (frameAgg_next (frameAgg_define hfa hd hit0) hn).1⟩
        ·
          cases t with
          | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
          | some fuel =>
            have hit0 := hfr.2.2.2 (.define result v) (by rw [hw]; exact List.mem_cons_self)
            have hfn := frameAgg_next (frameAgg_define hfr hd hit0) hn
            exact ⟨some fuel :: tc :: ts, .push hrest hfn.1 (by simpa using hpend)⟩
      | finish =>
        obtain ⟨fr1, s3, w3, hn, hsw⟩ := exec_bind_inv hsw
        obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
        cases hmp
        rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
        · exact ⟨_, .base (frameAgg_next hfa hn).1⟩
        ·
          cases t with
          | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
          | some fuel =>
            have hfn := frameAgg_next hfr hn
            exact ⟨some fuel :: tc :: ts, .push hrest hfn.1 (by simpa using hpend)⟩
      | unwind data destruct =>
        simp only at hsw
        have hsw_unw : ∃ d0 s3 w3,
            (((match rest with
              | [] => halt host d0 destruct
              | caller :: rest => do
                let held ← heldCopies caller
                pure { m with frames := { caller with work := [.storeBacks held, .unwind (.inr d0) destruct], pending := none } :: rest } :
                InterpM Fe.EVM.Env World Machine).run s3).run).exec I w3 = some (.ok (.ok (m', s'), w')) := by
          cases data with
          | inl p =>
            simp only at hsw
            obtain ⟨d0, s3, w3, -, hsw1⟩ := exec_bind_inv hsw
            exact ⟨d0, s3, w3, hsw1⟩
          | inr d0 =>
            simp only at hsw
            exact ⟨d0, s1, w1, hsw⟩
        obtain ⟨d0, s3, w3, hsw⟩ := hsw_unw
        cases rest with
        | nil =>
          simp only at hsw
          exact False.elim (halt_exec_false hsw)
        | cons caller rest' =>
          simp only at hsw
          obtain ⟨held, s4, w4, -, hsw⟩ := exec_bind_inv hsw
          obtain ⟨hmp, -, -⟩ := exec_pure_inv hsw
          cases hmp
          rcases hs.cons_cases with ⟨_, hnil, _, _⟩ | ⟨cc0, rc0, t, tc, ts, hcr0, _, hrest, _, _⟩
          · cases hnil
          · cases hcr0
            rcases hrest.cons_cases with ⟨fc, rfl, htc, hfa⟩ | ⟨cc, rc, tc', tc'', ts', rfl, htc, hrest', hcaller, hpend'⟩
            · cases htc
              refine ⟨_, .base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' => ?_⟩⟩
              rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
            · cases htc
              cases tc with
              | none => exact ⟨none :: _, .push hrest' trivial (by simpa using hpend')⟩
              | some fc =>
                refine ⟨some fc :: _, .push hrest' ⟨hcaller.1, hcaller.2.1, hcaller.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend')⟩
                rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
      | _ => simp only at hsw; exact absurd hsw exec_throw_ne
    | nil =>
      rw [hw] at hst1
      cases hst_at : blk.statements[fr.stmt]? with
      | some stmt =>
        rw [hst_at] at hst1
        dsimp only at hst1
        obtain ⟨r, hes, hsum⟩ := exec_map_inv hst1
        cases hsum
        unfold execStatement statementWork at hes
        cases hsk : stmt.kind with
        | define result expr =>
          simp only [hsk] at hes
          cases expr with
          | call sp callee args effs =>
            simp only at hes
            obtain ⟨fn, s3, w3, hfn, hes⟩ := exec_bind_inv hes
            obtain ⟨argValues, s4, w4, -, hes⟩ := exec_bind_inv hes
            cases hfk : fn.kind with
            | intrinsic kind params resTy tyArgs =>
              simp only [hfk] at hes
              have not_agg : ∀ {fuel}, FrameAgg P fuel fr → ¬ IsAggVar P fuel fr.body result := by
                intro fuel hfa hagg
                rcases isAggVar_stmt hagg (array_getElem?_mem hblk) (array_getElem?_mem hst_at) hsk with
                  ⟨_, _, hc⟩ | ⟨_, hc, _⟩ | ⟨_, _, _, hc, f', rfl, hok⟩
                · cases hc
                · cases hc
                · cases hc
                  obtain ⟨hfn', -, -⟩ := exec_expectSome_inv hfn
                  cases hf' : f' with
                  | zero => rw [hf'] at hok; simp [aggRetOk] at hok
                  | succ f'' => rw [hf'] at hok; unfold aggRetOk at hok; rw [hfn'] at hok; cases fn; dsimp only at hfk; simp [hfk] at hok
              cases kind with
              | builtin name =>
                simp only at hes
                obtain ⟨⟨ps', args'⟩, s5, w5, -, hes⟩ := exec_bind_inv hes
                have hstop_ex : ∃ (stop : Option ((Nat × Nat ⊕ ByteArray) × Option Nat)) (s6 : InterpState) (w6 : World),
                    (((match stop with
                      | some (data, destruct) =>
                        if (m.frames.any (·.work.any (· matches .unwind ..))) = true then
                          match data with
                          | .inl (offset, len) => do
                            let data ← liftHost (host.memRead offset len)
                            halt host data destruct
                          | .inr data => do
                            let data ← pure data
                            halt host data destruct
                        else do
                          let __hc ← heldCopies fr
                          pure { m with frames := { fr with work := [.storeBacks __hc, .unwind data destruct] } :: rest }
                      | none => do
                        let v ← intrinsic P host (.builtin name) params resTy tyArgs argValues
                        let fr1 ← fr.define result v
                        let fr2 ← fr1.next
                        pure { m with frames := fr2 :: rest } :
                        InterpM Fe.EVM.Env World Machine).run s6).run).exec I w6 = some (.ok (.ok (m', s'), w')) := by
                  cases name <;> simp only at hes
                  case ReturnData =>
                    obtain ⟨_, _, _, -, hes⟩ := exec_bind_inv hes
                    obtain ⟨_, _, _, -, hes⟩ := exec_bind_inv hes
                    obtain ⟨stop, s6, w6, -, hes⟩ := exec_bind_inv hes
                    exact ⟨stop, s6, w6, hes⟩
                  case ReturnWord =>
                    obtain ⟨_, _, _, -, hes⟩ := exec_bind_inv hes
                    obtain ⟨stop, s6, w6, -, hes⟩ := exec_bind_inv hes
                    exact ⟨stop, s6, w6, hes⟩
                  case SelfDestruct =>
                    obtain ⟨_, _, _, -, hes⟩ := exec_bind_inv hes
                    obtain ⟨stop, s6, w6, -, hes⟩ := exec_bind_inv hes
                    exact ⟨stop, s6, w6, hes⟩
                  all_goals
                    obtain ⟨stop, s6, w6, -, hes⟩ := exec_bind_inv hes
                    exact ⟨stop, s6, w6, hes⟩
                obtain ⟨stop, s6, w6, hes⟩ := hstop_ex
                cases stop with
                | none =>
                  obtain ⟨v, s7, w7, -, hes⟩ := exec_bind_inv hes
                  obtain ⟨fr1, s8, w8, hd, hes⟩ := exec_bind_inv hes
                  obtain ⟨fr2, s9, w9, hn, hp1⟩ := exec_bind_inv hes
                  obtain ⟨h1, -, -⟩ := exec_pure_inv hp1
                  cases h1
                  rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
                  ·
                    have hfn := frameAgg_next (frameAgg_define hfa hd (fun ha => absurd ha (not_agg hfa))) hn
                    exact ⟨_, .base hfn.1⟩
                  ·
                    cases t with
                    | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
                    | some fuel =>
                      have hfn := frameAgg_next (frameAgg_define hfr hd (fun ha => absurd ha (not_agg hfr))) hn
                      exact ⟨some fuel :: tc :: ts, .push hrest hfn.1 (by simpa using hpend)⟩
                | some pair =>
                  simp only at hes
                  split at hes
                  · cases hpr : pair.1 with
                    | inl ol =>
                      rw [hpr] at hes
                      obtain ⟨data, s7, w7, -, hes⟩ := exec_bind_inv hes
                      exact False.elim (halt_exec_false hes)
                    | inr data =>
                      rw [hpr] at hes
                      obtain ⟨d0, s7, w7, -, hes⟩ := exec_bind_inv hes
                      exact False.elim (halt_exec_false hes)
                  · obtain ⟨held, _, _, _, hes⟩ := exec_bind_inv hes
                    obtain ⟨h1, -, -⟩ := exec_pure_inv hes
                    cases h1
                    rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
                    ·
                      refine ⟨_, .base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' => ?_⟩⟩
                      rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
                    ·
                      cases t with
                      | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
                      | some fuel =>
                        refine ⟨some fuel :: tc :: ts, .push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
                        rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
              | _ =>
                all_goals
                  simp only at hes
                  obtain ⟨v, s5, w5, -, hes⟩ := exec_bind_inv hes
                  obtain ⟨fr1, s6, w6, hd, hes⟩ := exec_bind_inv hes
                  obtain ⟨fr2, s7, w7, hn, hp1⟩ := exec_bind_inv hes
                  obtain ⟨h1, -, -⟩ := exec_pure_inv hp1
                  cases h1
                  rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
                  ·
                    have hfn := frameAgg_next (frameAgg_define hfa hd (fun ha => absurd ha (not_agg hfa))) hn
                    exact ⟨_, .base hfn.1⟩
                  ·
                    cases t with
                    | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
                    | some fuel =>
                      have hfn := frameAgg_next (frameAgg_define hfr hd (fun ha => absurd ha (not_agg hfr))) hn
                      exact ⟨some fuel :: tc :: ts, .push hrest hfn.1 (by simpa using hpend)⟩
            | body ow pr di rs bd =>
              simp only [hfk] at hes
              cases heff : effs.toList with
              | nil =>
                simp only [heff] at hes
                obtain ⟨h1, -, -⟩ := exec_pure_inv hes
                cases h1
                rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
                ·
                  refine ⟨_, .base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' => ?_⟩⟩
                  rcases List.mem_cons.mp hit' with rfl | hit'
                  · intro hagg
                    have hstmt := isAggVar_stmt hagg (array_getElem?_mem hblk) (array_getElem?_mem hst_at) hsk
                    rcases hstmt with ⟨_, _, hc⟩ | ⟨_, hc, _⟩ | ⟨_, _, _, hc, f', rfl, hok⟩
                    · cases hc
                    · cases hc
                    · cases hc; exact ⟨f', rfl, hok⟩
                  · cases hit'
                ·
                  cases t with
                  | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
                  | some fuel =>
                    refine ⟨some fuel :: tc :: ts, .push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
                    rcases List.mem_cons.mp hit' with rfl | hit'
                    · intro hagg
                      have hstmt := isAggVar_stmt hagg (array_getElem?_mem hblk) (array_getElem?_mem hst_at) hsk
                      rcases hstmt with ⟨_, _, hc⟩ | ⟨_, hc, _⟩ | ⟨_, _, _, hc, f', rfl, hok⟩
                      · cases hc
                      · cases hc
                      · cases hc; exact ⟨f', rfl, hok⟩
                    · cases hit'
              | cons arg more =>
                simp only [heff] at hes
                obtain ⟨⟨work1, fr1⟩, s5, w5, hloc, hp1⟩ := exec_bind_inv hes
                obtain ⟨h1, -, -⟩ := exec_pure_inv hp1
                cases h1
                have heff_ne : effs ≠ #[] := by intro h; rw [h] at heff; simp at heff
                rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
                ·
                  have hne : ¬ IsAggVar P fuel fr.body result := by
                    intro hagg
                    rcases isAggVar_stmt hagg (array_getElem?_mem hblk) (array_getElem?_mem hst_at) hsk with
                      ⟨_, _, hc⟩ | ⟨_, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> [cases hc; cases hc; exact heff_ne (by cases hc; rfl)]
                  obtain ⟨e1, e2, e3, -, e5, hw1⟩ := locateEffects_itemAgg hne _ rfl hloc
                  refine ⟨_, .base ⟨e1 ▸ hfa.1, ?_, e2 ▸ e3 ▸ hfa.2.2.1, fun it' hit' => e2 ▸ hw1 it' hit'⟩⟩
                  obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hfa.2.1
                  exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
                ·
                  cases t with
                  | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
                  | some fuel =>
                    have hne : ¬ IsAggVar P fuel fr.body result := by
                      intro hagg
                      rcases isAggVar_stmt hagg (array_getElem?_mem hblk) (array_getElem?_mem hst_at) hsk with
                        ⟨_, _, hc⟩ | ⟨_, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> [cases hc; cases hc; exact heff_ne (by cases hc; rfl)]
                    obtain ⟨e1, e2, e3, -, e5, hw1⟩ := locateEffects_itemAgg hne _ rfl hloc
                    refine ⟨some fuel :: tc :: ts, .push hrest ⟨e1 ▸ hfr.1, ?_, e2 ▸ e3 ▸ hfr.2.2.1, fun it' hit' => e2 ▸ hw1 it' hit'⟩ (by simpa using hpend)⟩
                    obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hfr.2.1
                    exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
          | load place _ =>
            simp only at hes
            obtain ⟨⟨r₀, ty₀, steps₀, fr₀⟩, s3, w3, hpb, hp1⟩ := exec_bind_inv hes
            obtain ⟨h1, -, -⟩ := exec_pure_inv hp1
            cases h1
            rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
            ·
              have hne : ¬ IsAggVar P fuel fr.body result := by
                intro hagg
                rcases isAggVar_stmt hagg (array_getElem?_mem hblk) (array_getElem?_mem hst_at) hsk with
                  ⟨_, _, hc⟩ | ⟨_, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> cases hc
              obtain ⟨e1, e2, e3, -, e5⟩ := placeBase_eq hpb
              refine ⟨_, .base ⟨e1 ▸ hfa.1, ?_, e2 ▸ e3 ▸ hfa.2.2.1, fun it' hit' => ?_⟩⟩
              · obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hfa.2.1
                exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
              · rcases List.mem_cons.mp hit' with rfl | hit'
                · exact e2 ▸ hne
                · cases hit'
            ·
              cases t with
              | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
              | some fuel =>
                have hne : ¬ IsAggVar P fuel fr.body result := by
                  intro hagg
                  rcases isAggVar_stmt hagg (array_getElem?_mem hblk) (array_getElem?_mem hst_at) hsk with
                    ⟨_, _, hc⟩ | ⟨_, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> cases hc
                obtain ⟨e1, e2, e3, -, e5⟩ := placeBase_eq hpb
                refine ⟨some fuel :: tc :: ts, .push hrest ⟨e1 ▸ hfr.1, ?_, e2 ▸ e3 ▸ hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
                · obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hfr.2.1
                  exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
                · rcases List.mem_cons.mp hit' with rfl | hit'
                  · exact e2 ▸ hne
                  · cases hit'
          | borrow place _ _ =>
            simp only at hes
            obtain ⟨⟨r₀, ty₀, steps₀, fr₀⟩, s3, w3, hpb, hp1⟩ := exec_bind_inv hes
            obtain ⟨h1, -, -⟩ := exec_pure_inv hp1
            cases h1
            rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
            ·
              have hne : ¬ IsAggVar P fuel fr.body result := by
                intro hagg
                rcases isAggVar_stmt hagg (array_getElem?_mem hblk) (array_getElem?_mem hst_at) hsk with
                  ⟨_, _, hc⟩ | ⟨_, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> cases hc
              obtain ⟨e1, e2, e3, -, e5⟩ := placeBase_eq hpb
              refine ⟨_, .base ⟨e1 ▸ hfa.1, ?_, e2 ▸ e3 ▸ hfa.2.2.1, fun it' hit' => ?_⟩⟩
              · obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hfa.2.1
                exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
              · rcases List.mem_cons.mp hit' with rfl | hit'
                · exact e2 ▸ hne
                · cases hit'
            ·
              cases t with
              | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
              | some fuel =>
                have hne : ¬ IsAggVar P fuel fr.body result := by
                  intro hagg
                  rcases isAggVar_stmt hagg (array_getElem?_mem hblk) (array_getElem?_mem hst_at) hsk with
                    ⟨_, _, hc⟩ | ⟨_, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> cases hc
                obtain ⟨e1, e2, e3, -, e5⟩ := placeBase_eq hpb
                refine ⟨some fuel :: tc :: ts, .push hrest ⟨e1 ▸ hfr.1, ?_, e2 ▸ e3 ▸ hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
                · obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hfr.2.1
                  exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
                · rcases List.mem_cons.mp hit' with rfl | hit'
                  · exact e2 ▸ hne
                  · cases hit'
          | makeView place _ =>
            simp only at hes
            obtain ⟨⟨r₀, ty₀, steps₀, fr₀⟩, s3, w3, hpb, hp1⟩ := exec_bind_inv hes
            obtain ⟨h1, -, -⟩ := exec_pure_inv hp1
            cases h1
            rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
            ·
              have hne : ¬ IsAggVar P fuel fr.body result := by
                intro hagg
                rcases isAggVar_stmt hagg (array_getElem?_mem hblk) (array_getElem?_mem hst_at) hsk with
                  ⟨_, _, hc⟩ | ⟨_, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> cases hc
              obtain ⟨e1, e2, e3, -, e5⟩ := placeBase_eq hpb
              refine ⟨_, .base ⟨e1 ▸ hfa.1, ?_, e2 ▸ e3 ▸ hfa.2.2.1, fun it' hit' => ?_⟩⟩
              · obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hfa.2.1
                exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
              · rcases List.mem_cons.mp hit' with rfl | hit'
                · exact e2 ▸ hne
                · cases hit'
            ·
              cases t with
              | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
              | some fuel =>
                have hne : ¬ IsAggVar P fuel fr.body result := by
                  intro hagg
                  rcases isAggVar_stmt hagg (array_getElem?_mem hblk) (array_getElem?_mem hst_at) hsk with
                    ⟨_, _, hc⟩ | ⟨_, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> cases hc
                obtain ⟨e1, e2, e3, -, e5⟩ := placeBase_eq hpb
                refine ⟨some fuel :: tc :: ts, .push hrest ⟨e1 ▸ hfr.1, ?_, e2 ▸ e3 ▸ hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
                · obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hfr.2.1
                  exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
                · rcases List.mem_cons.mp hit' with rfl | hit'
                  · exact e2 ▸ hne
                  · cases hit'
          | _ =>
            all_goals
              simp only at hes
              exact step_evalExpr_agg hs hblk hst_at hsk (fun _ _ _ _ h => by cases h) hes
        | store destination value =>
          simp only [hsk] at hes
          obtain ⟨v, s3, w3, -, hes⟩ := exec_bind_inv hes
          obtain ⟨⟨r₀, ty₀, steps₀, fr₀⟩, s4, w4, hpb, hp1⟩ := exec_bind_inv hes
          obtain ⟨h1, -, -⟩ := exec_pure_inv hp1
          cases h1
          rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
          ·
            obtain ⟨e1, e2, e3, -, e5⟩ := placeBase_eq hpb
            refine ⟨_, .base ⟨e1 ▸ hfa.1, ?_, e2 ▸ e3 ▸ hfa.2.2.1, fun it' hit' => ?_⟩⟩
            · obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hfa.2.1
              exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
            · rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']
          · cases t with
            | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
            | some fuel =>
              obtain ⟨e1, e2, e3, -, e5⟩ := placeBase_eq hpb
              refine ⟨some fuel :: tc :: ts, .push hrest ⟨e1 ▸ hfr.1, ?_, e2 ▸ e3 ▸ hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
              · obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hfr.2.1
                exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
              · rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']
        | «end» access =>
          simp only [hsk] at hes
          cases hsess : fr.sessions.find? (·.1 == access) with
          | some p1 =>
            simp only [hsess] at hes
            obtain ⟨h1, -, -⟩ := exec_pure_inv hes
            cases h1
            rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
            ·
              exact ⟨[none, some fuel], .push (.base ⟨hfa.1, hfa.2.1, hfa.2.2.1, hfa.2.2.2⟩) trivial (fun _ _ => trivial)⟩
            ·
              cases t with
              | none => exact ⟨none :: none :: tc :: ts, .push (.push hrest trivial (by simpa using hpend)) trivial (fun _ h => by cases h)⟩
              | some fuel =>
                exact ⟨none :: some fuel :: tc :: ts, .push (.push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2⟩ (by simpa using hpend)) trivial (fun _ _ => trivial)⟩
          | none =>
            simp only [hsess] at hes
            cases hbor : fr.borrows.find? (·.1 == access) with
            | some p2 =>
              simp only [hbor] at hes
              obtain ⟨h1, -, -⟩ := exec_pure_inv hes
              cases h1
              rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
              ·
                refine ⟨_, .base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' => ?_⟩⟩
                rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
              ·
                cases t with
                | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
                | some fuel =>
                  refine ⟨some fuel :: tc :: ts, .push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
                  rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
            | none =>
              simp only [hbor] at hes
              obtain ⟨fr1, s3, w3, hn, hp1⟩ := exec_bind_inv hes
              obtain ⟨h1, -, -⟩ := exec_pure_inv hp1
              cases h1
              rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
              · exact ⟨_, .base (frameAgg_next hfa hn).1⟩
              ·
                cases t with
                | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
                | some fuel =>
                  have hfn := frameAgg_next hfr hn
                  exact ⟨some fuel :: tc :: ts, .push hrest hfn.1 (by simpa using hpend)⟩
        | checkIndex index array =>
          simp only [hsk] at hes
          obtain ⟨n, s3, w3, -, hes⟩ := exec_bind_inv hes
          obtain ⟨info, s4, w4, -, hes⟩ := exec_bind_inv hes
          cases hkind : info.kind <;> simp only [hkind] at hes
          case array elem len =>
            by_cases hlt : n < len
            · simp only [hlt, ↓reduceIte] at hes
              obtain ⟨fr1, s5, w5, hn, hp1⟩ := exec_bind_inv hes
              obtain ⟨h1, -, -⟩ := exec_pure_inv hp1
              cases h1
              rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
              · exact ⟨_, .base (frameAgg_next hfa hn).1⟩
              ·
                cases t with
                | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
                | some fuel =>
                  have hfn := frameAgg_next hfr hn
                  exact ⟨some fuel :: tc :: ts, .push hrest hfn.1 (by simpa using hpend)⟩
            · simp only [hlt, ↓reduceIte] at hes
              simp at hes
          all_goals exact absurd hes exec_throw_ne
        | drop target =>
          simp only [hsk] at hes
          obtain ⟨drops, s3, w3, -, hes⟩ := exec_bind_inv hes
          obtain ⟨parts, s4, w4, -, hes⟩ := exec_bind_inv hes
          cases target with
          | value v =>
            simp only at hes
            obtain ⟨ty, s5, w5, -, hes⟩ := exec_bind_inv hes
            obtain ⟨val, s6, w6, -, hes⟩ := exec_bind_inv hes
            obtain ⟨h1, -, -⟩ := exec_pure_inv hes
            cases h1
            rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
            ·
              refine ⟨_, .base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' => ?_⟩⟩
              rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
            ·
              cases t with
              | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
              | some fuel =>
                refine ⟨some fuel :: tc :: ts, .push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
                rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
          | place place =>
            simp only at hes
            obtain ⟨h1, -, -⟩ := exec_pure_inv hes
            cases h1
            rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
            ·
              refine ⟨_, .base ⟨hfa.1, hfa.2.1, hfa.2.2.1, fun it' hit' => ?_⟩⟩
              rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
            ·
              cases t with
              | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
              | some fuel =>
                refine ⟨some fuel :: tc :: ts, .push hrest ⟨hfr.1, hfr.2.1, hfr.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend)⟩
                rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
      | none =>
        rw [hst_at] at hst1
        dsimp only at hst1
        obtain ⟨fr1, s2, w2, haf, het⟩ := exec_bind_inv hst1
        unfold execTerminator at het
        cases hterm : blk.terminator with
        | goto target =>
          simp only [hterm] at het
          obtain ⟨fr2, s3, w3, hj, hp⟩ := exec_bind_inv het
          obtain ⟨h1, -, -⟩ := exec_pure_inv hp
          cases h1
          rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
          ·
            have haf' := frameAgg_applyFlags hfa haf
            exact ⟨_, .base (frameAgg_jump haf'.2.2.2.2.2 hj).1⟩
          · cases t with
            | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
            | some fuel =>
              have haf' := frameAgg_applyFlags hfr haf
              have hj' := frameAgg_jump haf'.2.2.2.2.2 hj
              exact ⟨some fuel :: tc :: ts, .push hrest hj'.1 (by simpa using hpend)⟩
        | branch cond thenT elseT =>
          simp only [hterm] at het
          obtain ⟨vc, s3, w3, -, het⟩ := exec_bind_inv het
          cases vc <;> simp only at het
          case bool b =>
            obtain ⟨fr2, s4, w4, hj, hp⟩ := exec_bind_inv het
            obtain ⟨h1, -, -⟩ := exec_pure_inv hp
            cases h1
            rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
            ·
              have haf' := frameAgg_applyFlags hfa haf
              exact ⟨_, .base (frameAgg_jump haf'.2.2.2.2.2 hj).1⟩
            ·
              cases t with
              | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
              | some fuel =>
                have haf' := frameAgg_applyFlags hfr haf
                have hj' := frameAgg_jump haf'.2.2.2.2.2 hj
                exact ⟨some fuel :: tc :: ts, .push hrest hj'.1 (by simpa using hpend)⟩
          all_goals exact absurd het exec_throw_ne
        | matchEnum val _ cases_ def_ =>
          simp only [hterm] at het
          obtain ⟨tag, s3, w3, -, het⟩ := exec_bind_inv het
          cases htg : (cases_.find? (·.variant == tag)).map (·.target) <|> def_ with
          | none => rw [htg] at het; exact absurd het exec_throw_ne
          | some target =>
            rw [htg] at het
            obtain ⟨fr2, s4, w4, hj, hp⟩ := exec_bind_inv het
            obtain ⟨h1, -, -⟩ := exec_pure_inv hp
            cases h1
            rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
            ·
              have haf' := frameAgg_applyFlags hfa haf
              exact ⟨_, .base (frameAgg_jump haf'.2.2.2.2.2 hj).1⟩
            ·
              cases t with
              | none => exact ⟨none :: tc :: ts, .push hrest trivial (by simpa using hpend)⟩
              | some fuel =>
                have haf' := frameAgg_applyFlags hfr haf
                have hj' := frameAgg_jump haf'.2.2.2.2.2 hj
                exact ⟨some fuel :: tc :: ts, .push hrest hj'.1 (by simpa using hpend)⟩
        | fail f_msg =>
          simp only [hterm] at het
          cases f_msg with
          | assert msg? =>
            cases msg? <;> simp only [exec_liftHost] at het <;> simp at het
        | «unreachable» =>
          simp only [hterm] at het
          exact absurd het exec_throw_ne
        | yield val resume =>
          simp only [hterm] at het
          obtain ⟨v, s3, w3, -, het⟩ := exec_bind_inv het
          rcases hs.cons_cases with ⟨fuel, rfl, rfl, hfa⟩ | ⟨caller_c, rest_c, t, tc, ts, rfl, rfl, hrest, hfr, hpend⟩
          · have hok := hfa.1
            cases hfl : fuel with
            | zero => rw [hfl] at hok; simp [aggRetOk] at hok
            | succ f' =>
              rw [hfl] at hok
              obtain ⟨fn, ow, pr, di, res, hfn, hk⟩ := hfa.2.1
              rcases fn with ⟨fn_nm, fn_mr, fn_kd⟩
              simp only at hk; subst hk
              unfold aggRetOk at hok
              rw [hfn] at hok
              simp only [Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff] at hok
              have hblk_ok := (hok blk (array_getElem?_mem hblk)).1
              rw [hterm] at hblk_ok; simp at hblk_ok
          · cases t with
            | some fuel =>
              have hok := hfr.1
              cases hfl : fuel with
              | zero => rw [hfl] at hok; simp [aggRetOk] at hok
              | succ f' =>
                rw [hfl] at hok
                obtain ⟨fn, ow, pr, di, res, hfn, hk⟩ := hfr.2.1
                rcases fn with ⟨fn_nm, fn_mr, fn_kd⟩
                simp only at hk; subst hk
                unfold aggRetOk at hok
                rw [hfn] at hok
                simp only [Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff] at hok
                have hblk_ok := (hok blk (array_getElem?_mem hblk)).1
                rw [hterm] at hblk_ok; simp at hblk_ok
            | none =>
              simp only at het
              let caller := caller_c
              let rest' := rest_c
              cases hcp : caller_c.pending with
                | none => rw [hcp] at het; exact absurd het exec_throw_ne
                | some pend =>
                  rw [hcp] at het
                  rcases pend with ⟨pk, copies⟩
                  cases hpk : pk with
                  | slide => rw [hpk] at het; exact absurd het exec_throw_ne
                  | item => rw [hpk] at het; exact absurd het exec_throw_ne
                  | define result =>
                    rw [hpk] at het
                    by_cases hses : (caller_c.sessions.any fun x => x.1 == result) = true
                    · simp only [hses, ↓reduceIte] at het
                      obtain ⟨_, _, _, hobl, _⟩ := exec_bind_inv het
                      exact absurd hobl exec_throw_ne
                    · simp only [hses, Bool.false_eq_true, ↓reduceIte] at het
                      obtain ⟨susp, s4, w4, -, het⟩ := exec_bind_inv het
                      obtain ⟨fr2, s5, w5, hd, het⟩ := exec_bind_inv het
                      obtain ⟨fr3, s6, w6, hn, hp⟩ := exec_bind_inv het
                      obtain ⟨h1, -, -⟩ := exec_pure_inv hp
                      cases h1
                      rcases hrest.cons_cases with ⟨fc, rfl, htc, hcaller⟩ | ⟨cc, rc, tc', tc'', ts', rfl, htc, hrest', hcaller, hpend'⟩
                      · cases htc
                        have hnot : ¬ IsAggVar P fc caller_c.body result := by
                          intro hagg
                          have hsome := hpend fc rfl
                          rw [hcp, hpk] at hsome
                          obtain ⟨_, hc⟩ := hsome hagg
                          cases hc
                        have hcaller0 : FrameAgg P fc { caller_c with pending := none, sessions := caller_c.sessions.push (result, susp, copies) } :=
                          ⟨hcaller.1, hcaller.2.1, hcaller.2.2.1, hcaller.2.2.2⟩
                        have hfn := frameAgg_next (frameAgg_define hcaller0 hd (fun h => absurd h hnot)) hn
                        exact ⟨_, .base hfn.1⟩
                      · cases htc
                        cases tc with
                        | none => exact ⟨none :: tc'' :: ts', .push hrest' trivial (by simpa using hpend')⟩
                        | some fc =>
                          have hnot : ¬ IsAggVar P fc caller_c.body result := by
                            intro hagg
                            have hsome := hpend fc rfl
                            rw [hcp, hpk] at hsome
                            obtain ⟨_, hc⟩ := hsome hagg
                            cases hc
                          have hcaller0 : FrameAgg P fc { caller_c with pending := none, sessions := caller_c.sessions.push (result, susp, copies) } :=
                            ⟨hcaller.1, hcaller.2.1, hcaller.2.2.1, hcaller.2.2.2⟩
                          have hfn := frameAgg_next (frameAgg_define hcaller0 hd (fun h => absurd h hnot)) hn
                          exact ⟨some fc :: tc'' :: ts', .push hrest' hfn.1 (by simpa using hpend')⟩
        | «return» value =>
          simp only [hterm] at het
          split at het
          · exact absurd het exec_throw_ne
          · have hret_v : ∃ v s3 w3, RetVal fr1 value v ∧
                (((match rest with
                  | [] => pure (Sum.inr v)
                  | caller :: rest => do
                    let some pending := caller.pending | malformed "return to a frame that made no call"
                    let caller := { caller with pending := none }
                    match pending.kind with
                    | .define result =>
                      pure (.inl { m with frames := { caller with work := [.storeBacks pending.copies.toList, .define result v] } :: rest })
                    | .slide => pure (.inl { m with frames := { caller with work := [.storeBacks pending.copies.toList, .finish] } :: rest })
                    | .item => do
                      match caller.work with
                      | item :: items => do
                        let (work, caller) ← deliver P host caller v item
                        pure (.inl { m with frames := { caller with work := work ++ items } :: rest })
                      | [] => malformed "a return to a work item that is not there" :
                  InterpM Fe.EVM.Env World (Machine ⊕ Value)).run s3).run).exec I w3 =
                  some (.ok (.ok (Sum.inl m', s'), w')) := by
              cases hval : value with
              | none =>
                simp only [hval] at het
                obtain ⟨v, s3, w3, hp0, het0⟩ := exec_bind_inv het
                obtain ⟨rfl, rfl, rfl⟩ := exec_pure_inv hp0
                exact ⟨_, s3, w3, rfl, het0⟩
              | some operand =>
                simp only [hval] at het
                obtain ⟨v, s3, w3, hv, het0⟩ := exec_bind_inv het
                exact ⟨v, s3, w3, exec_retVal_inv (value := some operand) hv, het0⟩
            obtain ⟨v, s3, w3, hrv_rel, het⟩ := hret_v
            cases rest with
            | nil =>
              simp only at het
              obtain ⟨h1, -, -⟩ := exec_pure_inv het
              cases h1
            | cons caller rest' =>
              simp only at het
              cases hcp : caller.pending with
              | none => rw [hcp] at het; exact absurd het exec_throw_ne
              | some pend =>
                rw [hcp] at het
                rcases pend with ⟨pk, copies⟩
                cases hpk : pk with
                | define result =>
                  rw [hpk] at het
                  obtain ⟨h1, -, -⟩ := exec_pure_inv het
                  cases h1
                  rcases hs.cons_cases with ⟨_, hnil, _, _⟩ | ⟨cc0, rc0, t, tc, ts, hcr0, _, hrest, hfr, hpend⟩
                  · cases hnil
                  · cases hcr0
                    rcases hrest.cons_cases with ⟨fc, rfl, htc, hcaller⟩ | ⟨cc, rc, tc', tc'', ts', rfl, htc, hrest', hcaller, hpend'⟩
                    · cases htc
                      have hx : IsAggVar P fc caller.body result → ∃ fs, v = .agg fs := by
                        intro hagg
                        have hsome := hpend fc rfl
                        rw [hcp, hpk] at hsome
                        obtain ⟨f', rfl⟩ := hsome hagg
                        have haf' := frameAgg_applyFlags hfr haf
                        exact @frameAgg_return P f' fr value blk v hfr hblk hterm
                          (by simpa [RetVal, haf'.2.2.1] using hrv_rel)
                      refine ⟨_, .base ⟨hcaller.1, hcaller.2.1, hcaller.2.2.1, fun it' hit' => ?_⟩⟩
                      rcases List.mem_cons.mp hit' with rfl | hit' <;>
                        [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [exact hx; cases hit']]
                    · cases htc
                      cases tc with
                      | none => exact ⟨none :: _, .push hrest' trivial (by simpa using hpend')⟩
                      | some fc =>
                        have hx : IsAggVar P fc caller.body result → ∃ fs, v = .agg fs := by
                          intro hagg
                          have hsome := hpend fc rfl
                          rw [hcp, hpk] at hsome
                          obtain ⟨f', rfl⟩ := hsome hagg
                          have haf' := frameAgg_applyFlags hfr haf
                          exact @frameAgg_return P f' fr value blk v hfr hblk hterm
                            (by simpa [RetVal, haf'.2.2.1] using hrv_rel)
                        refine ⟨some fc :: _, .push hrest' ⟨hcaller.1, hcaller.2.1, hcaller.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend')⟩
                        rcases List.mem_cons.mp hit' with rfl | hit' <;>
                          [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [exact hx; cases hit']]
                | slide =>
                  rw [hpk] at het
                  obtain ⟨h1, -, -⟩ := exec_pure_inv het
                  cases h1
                  rcases hs.cons_cases with ⟨_, hnil, _, _⟩ | ⟨cc0, rc0, t, tc, ts, hcr0, _, hrest, _, _⟩
                  · cases hnil
                  · cases hcr0
                    rcases hrest.cons_cases with ⟨fc, rfl, htc, hcaller⟩ | ⟨cc, rc, tc', tc'', ts', rfl, htc, hrest', hcaller, hpend'⟩
                    · cases htc
                      refine ⟨_, .base ⟨hcaller.1, hcaller.2.1, hcaller.2.2.1, fun it' hit' => ?_⟩⟩
                      rcases List.mem_cons.mp hit' with rfl | hit' <;>
                        [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
                    · cases htc
                      cases tc with
                      | none => exact ⟨none :: _, .push hrest' trivial (by simpa using hpend')⟩
                      | some fc =>
                        refine ⟨some fc :: _, .push hrest' ⟨hcaller.1, hcaller.2.1, hcaller.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend')⟩
                        rcases List.mem_cons.mp hit' with rfl | hit' <;>
                          [trivial; rcases List.mem_cons.mp hit' with rfl | hit' <;> [trivial; cases hit']]
                | item =>
                  rw [hpk] at het
                  cases hcw : caller.work with
                  | nil => rw [hcw] at het; exact absurd het exec_throw_ne
                  | cons it0 items0 =>
                    rw [hcw] at het
                    obtain ⟨⟨work1, caller1⟩, s4, w4, hdel, hp1⟩ := exec_bind_inv het
                    obtain ⟨h1, -, -⟩ := exec_pure_inv hp1
                    cases h1
                    rcases hs.cons_cases with ⟨_, hnil, _, _⟩ | ⟨cc0, rc0, t, tc, ts, hcr0, _, hrest, _, _⟩
                    · cases hnil
                    · cases hcr0
                      rcases hrest.cons_cases with ⟨fc, rfl, htc, hcaller⟩ | ⟨cc, rc, tc', tc'', ts', rfl, htc, hrest', hcaller, hpend'⟩
                      · cases htc
                        have hit0 := hcaller.2.2.2 it0 (by rw [hcw]; exact List.mem_cons_self)
                        rw [← hcw] at hdel
                        obtain ⟨e1, e2, e3, -, hwk⟩ := deliver_itemAgg (fr := { caller with pending := none }) hit0 hdel
                        refine ⟨_, .base ⟨e1 ▸ hcaller.1, ?_, e2 ▸ e3 ▸ hcaller.2.2.1, fun it' hit' => ?_⟩⟩
                        · obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hcaller.2.1
                          exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
                        · rcases List.mem_append.mp hit' with hm1 | hm2 <;>
                            [exact e2 ▸ hwk it' hm1; exact e2 ▸ hcaller.2.2.2 it' (by rw [hcw]; exact List.mem_cons_of_mem _ hm2)]
                      · cases htc
                        cases tc with
                        | none => exact ⟨none :: _, .push hrest' trivial (by simpa using hpend')⟩
                        | some fc =>
                          have hit0 := hcaller.2.2.2 it0 (by rw [hcw]; exact List.mem_cons_self)
                          rw [← hcw] at hdel
                          obtain ⟨e1, e2, e3, -, hwk⟩ := deliver_itemAgg (fr := { caller with pending := none }) hit0 hdel
                          refine ⟨some fc :: _, .push hrest' ⟨e1 ▸ hcaller.1, ?_, e2 ▸ e3 ▸ hcaller.2.2.1, fun it' hit' => ?_⟩ (by simpa using hpend')⟩
                          · obtain ⟨fn', ow, pr, di, res, hfn', hk'⟩ := hcaller.2.1
                            exact ⟨fn', ow, pr, di, res, e1 ▸ hfn', e2 ▸ hk'⟩
                          · rcases List.mem_append.mp hit' with hm1 | hm2 <;>
                              [exact e2 ▸ hwk it' hm1; exact e2 ▸ hcaller.2.2.2 it' (by rw [hcw]; exact List.mem_cons_of_mem _ hm2)]

theorem aggRetOk_sound {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fuel : Nat} {fid : FuncId} (hok : aggRetOk P fuel fid = true) {args : Array Value}
    {effects : Array (Nat × Ref)} {s s' : InterpState} {w w' : World} {v : Value}
    (h : ReturnsTo P host I fid args effects [] s w v s' w') : ∃ fs, v = .agg fs := by
  obtain ⟨fr₀, s₀, w₀, frR, he, hsteps, hat⟩ := h
  have hst : StackAgg P [fr₀] [some fuel] := .base (frameAgg_enter hok he)
  have hinv : ∀ {m : Machine} {sm : InterpState} {wm : World} {m' : Machine} {sm' : InterpState} {wm' : World},
      Steps P host I m sm wm m' sm' wm' → ∀ tags, StackAgg P m.frames tags →
        ∃ tags', StackAgg P m'.frames tags' := by
    intro m sm wm m' sm' wm' hs
    induction hs with
    | refl => exact fun tags ht => ⟨tags, ht⟩
    | step h1 _ ih =>
      intro tags ht
      obtain ⟨tags₁, ht₁⟩ := stackAgg_step ht h1
      exact ih tags₁ ht₁
  obtain ⟨tags', hfin⟩ := hinv hsteps [some fuel] hst
  cases hfin with
  | base hfa =>
    obtain ⟨-, -, -, -, blk, ret, hb, -, hterm, hrv⟩ := hat
    exact frameAgg_return hfa hb hterm hrv

end AggRet

end Arm

/-! ## H's side -/

section H

open Fe.Sonatina Fe.Sonatina.H

variable {S : HSection} {I : ExecutionEnv}

/-- The key of a dispatch case, an immediate. -/
def immKey : Fe.Sonatina.Operand → Nat
  | .imm _ k => k
  | .var _ => 0

/-- The selector H's dispatch computes: the first calldata word shifted right by 224 bits, truncated to 32 bits. -/
def selH (I : ExecutionEnv) : Nat := wrap 32 ((uInt256OfByteArray (I.calldata.readBytes 0 32)).toNat >>> 224)

theorem step_calldataSize (c : H.Ctx) (env : HEnv) (st : H.State) :
    stepInst c I env st (.base (.evm .calldataSize [])) = .ok [.int 256 (UInt256.ofNat I.calldata.size).toNat] st :=
  rfl

theorem step_lt4 (c : H.Ctx) {env : HEnv} (st : H.State) {x n : Nat} (h : env[x]? = some (.int 256 n)) :
    stepInst c I env st (.base (.cmp .lt (.var x) (.imm 256 4))) = .ok [.int 1 (if n < 4 then 1 else 0)] st := by
  simp only [stepInst, evalOp, h, H.Val.isScalar, H.Val.bits, CmpOp.eval, H.State.word, H.Val.word, beq_self_eq_true,
    ite_true]
  by_cases hn : n < 4 <;> simp [hn]

theorem step_calldataLoad0 (c : H.Ctx) (env : HEnv) (st : H.State) :
    stepInst c I env st (.base (.evm .calldataLoad [.imm 256 0])) =
      .ok [.int 256 (uInt256OfByteArray (I.calldata.readBytes 0 32)).toNat] st :=
  rfl

theorem step_shr224 (c : H.Ctx) {env : HEnv} (st : H.State) {a n : Nat} (h : env[a]? = some (.int 256 n)) :
    stepInst c I env st (.base (.bin .shr (.imm 256 224) (.var a))) = .ok [.int 256 (n >>> 224)] st := by
  simp [stepInst, evalOp, h, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits, BinOp.eval]

theorem step_trunc32 (c : H.Ctx) {env : HEnv} (st : H.State) {b n : Nat} (h : env[b]? = some (.int 256 n)) :
    stepInst c I env st (.base (.cast .trunc (.var b) (.int 32))) = .ok [.int 32 (wrap 32 n)] st := by
  simp [stepInst, evalOp, h, H.Val.isScalar, H.castVal, Ty.value, Ty.bits, CastOp.eval, H.State.word, H.Val.word,
    H.widths]

/-- `br_table` on immediate keys: the target of the first case whose key is the scrutinee's, else the default. -/
theorem stepTerm_brTable {env : HEnv} {st : H.State} {c sel bD : Nat} {cases : List (Fe.Sonatina.Operand × Nat)}
    (hc : env[c]? = some (.int 32 sel)) (hk : ∀ x ∈ cases, ∃ k, x.1 = .imm 32 k) :
    stepTerm I env st (.base (.brTable (.var c) (some bD) cases)) =
      .goto (((cases.find? fun x => immKey x.1 == sel).map (·.2)).getD bD) := by
  have hm : ∀ (l : List (Fe.Sonatina.Operand × Nat)), (∀ x ∈ l, ∃ k, x.1 = .imm 32 k) →
      l.mapM (caseEval st.word env) = some (l.map fun x => (immKey x.1, x.2)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro h
      obtain ⟨k, hx⟩ := h x List.mem_cons_self
      obtain ⟨o, b⟩ := x
      simp only at hx
      subst hx
      simp [List.mapM_cons, caseEval, evalOp, scalarWord, H.Val.isScalar, H.State.word, H.Val.word, immKey,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
  simp only [stepTerm, evalOp, hc, hm cases hk, H.Val.isScalar, ite_true, H.State.word, H.Val.word, List.find?_map,
    Option.map_map]
  cases hf : cases.find? (fun x => immKey x.1 == sel) <;> simp [hf, Function.comp_def]

theorem runtimeRoot?_some {f : HFunc} {bD : Nat} {cases : List (Fe.Sonatina.Operand × Nat)}
    (h : runtimeRoot? f = some (bD, cases)) :
    ∃ b1 bS id1 idS x y a b c tx ty ta tb tc, prologue? f = some b1 ∧
      f.block? b1 = some ⟨id1, [], [⟨[(x, tx)], .base (.evm .calldataSize [])⟩,
        ⟨[(y, ty)], .base (.cmp .lt (.var x) (.imm 256 4))⟩], .base (.br (.var y) bD bS)⟩ ∧
      f.block? bS = some ⟨idS, [], [⟨[(a, ta)], .base (.evm .calldataLoad [.imm 256 0])⟩,
        ⟨[(b, tb)], .base (.bin .shr (.imm 256 224) (.var a))⟩, ⟨[(c, tc)], .base (.cast .trunc (.var b) (.int 32))⟩],
        .base (.brTable (.var c) (some bD) cases)⟩ := by
  unfold runtimeRoot? at h
  obtain ⟨b1, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hb1
    split at h
    · rename_i hc1
      obtain ⟨rfl, rfl⟩ := hc1
      split at h
      · rename_i hbS
        split at h
        · rename_i hc2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hc2
          cases h
          exact ⟨b1, _, _, _, _, _, _, _, _, _, _, _, _, _, hp, hb1, hbS⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The dispatch's first block: the size test runs to its end, and its branch only jumps. -/
theorem sizeTest_body {x y : Nat} {tx ty : Ty} {env : HEnv} {st : H.State} {o : BOut}
    (h : ExecBody S I env [⟨[(x, tx)], .base (.evm .calldataSize [])⟩,
      ⟨[(y, ty)], .base (.cmp .lt (.var x) (.imm 256 4))⟩] st o) :
    ∃ env', env'[y]? = some (.int 1 (if (UInt256.ofNat I.calldata.size).toNat < 4 then 1 else 0)) ∧
      o = .cont env' st := by
  rcases body_cons rfl h with ⟨vals, st', env', hi, hbv, hr⟩ | ⟨e', hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_calldataSize] at hi <;> cases hi
  obtain rfl := bindVals_one hbv
  rcases body_cons rfl hr with ⟨vals, st', env', hi, hbv, hr⟩ | ⟨e', hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_lt4 (h := Std.TreeMap.getElem?_insert_self)] at hi <;> cases hi
  obtain rfl := bindVals_one hbv
  cases hr
  exact ⟨_, Std.TreeMap.getElem?_insert_self, rfl⟩

/-- The dispatch's selector block: the selector, then the table. -/
theorem selector_body {a b c : Nat} {ta tb tc : Ty} {env : HEnv} {st : H.State} {o : BOut}
    (h : ExecBody S I env [⟨[(a, ta)], .base (.evm .calldataLoad [.imm 256 0])⟩,
      ⟨[(b, tb)], .base (.bin .shr (.imm 256 224) (.var a))⟩, ⟨[(c, tc)], .base (.cast .trunc (.var b) (.int 32))⟩]
      st o) :
    ∃ env', env'[c]? = some (.int 32 (selH I)) ∧ o = .cont env' st := by
  rcases body_cons rfl h with ⟨vals, st', env', hi, hbv, hr⟩ | ⟨e', hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_calldataLoad0] at hi <;> cases hi
  obtain rfl := bindVals_one hbv
  rcases body_cons rfl hr with ⟨vals, st', env', hi, hbv, hr⟩ | ⟨e', hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_shr224 (h := Std.TreeMap.getElem?_insert_self)] at hi <;> cases hi
  obtain rfl := bindVals_one hbv
  rcases body_cons rfl hr with ⟨vals, st', env', hi, hbv, hr⟩ | ⟨e', hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_trunc32 (h := Std.TreeMap.getElem?_insert_self)] at hi <;> cases hi
  obtain rfl := bindVals_one hbv
  cases hr
  exact ⟨_, Std.TreeMap.getElem?_insert_self, rfl⟩

/-- B4's H side: a run of the runtime root function goes on, with the state unchanged, in the default block when the
    calldata is shorter than a selector, and otherwise in the block of the first case whose key is the selector `selH`,
    or the default block when there is none. -/
theorem root_run {f : HFunc} {bD : Nat} {cases : List (Fe.Sonatina.Operand × Nat)}
    (hroot : runtimeRoot? f = some (bD, cases)) (hk : ∀ x ∈ cases, ∃ k, x.1 = .imm 32 k) {e : HBlock}
    (he : f.blocks.head? = some e) {env : HEnv} {st : H.State} {o : FOut} (h : ExecBlocks S I f env none e.id st o) :
    ∃ env' prev, ExecBlocks S I f env' prev
      (if (UInt256.ofNat I.calldata.size).toNat < 4 then bD
        else ((cases.find? fun x => immKey x.1 == selH I).map (·.2)).getD bD) st o := by
  obtain ⟨b1, bS, id1, idS, x, y, a, b, c, tx, ty, ta, tb, tc, hp, hb1, hbS⟩ := runtimeRoot?_some hroot
  have h1 := prologue_run hp he h
  rcases blocks_noPhis hb1 rfl h1 with ⟨env₂, st₂, d, hbody, ht, hr⟩ | ⟨env₂, st₂, _, hbody, ht, _⟩ |
      ⟨env₂, st₂, _, hbody, ht, _⟩ | ⟨out, hbody, ho⟩ <;>
    obtain ⟨env', hy, ho'⟩ := sizeTest_body hbody <;> cases ho'
  · simp only [stepTerm, evalOp, hy, H.Val.isScalar, ite_true, H.State.word, H.Val.word, TRes.goto.injEq] at ht
    subst ht
    by_cases hlt : (UInt256.ofNat I.calldata.size).toNat < 4
    · simp only [hlt, ite_true, bne_iff_ne, ne_eq, one_ne_zero, not_false_eq_true] at hr ⊢
      exact ⟨_, _, hr⟩
    · simp only [hlt, ite_false, bne_self_eq_false, Bool.false_eq_true] at hr ⊢
      rcases blocks_noPhis hbS rfl hr with ⟨env₃, st₃, d', hbody', ht', hr₃⟩ | ⟨env₃, st₃, _, hbody', ht', _⟩ |
          ⟨env₃, st₃, _, hbody', ht', _⟩ | ⟨out, hbody', ho'⟩ <;>
        obtain ⟨env'', hc, ho''⟩ := selector_body hbody' <;> cases ho'' <;>
        rw [stepTerm_brTable hc hk] at ht' <;> cases ht'
      exact ⟨_, _, hr₃⟩
  · simp [stepTerm, evalOp, hy, H.Val.isScalar] at ht
  · simp [stepTerm, evalOp, hy, H.Val.isScalar] at ht

end H

/-! ## Soundness -/

section Sound

open Fe.Sonatina Fe.Sonatina.H

variable {S : HSection} {I : ExecutionEnv}

/-- H's selector is fe-spec's. -/
theorem selH_eq (I : ExecutionEnv) : selH I = bytesNat (I.calldata.readWithPadding 0 32) / 2 ^ 224 := by
  rw [selector_eq, selWord_toNat, selH]
  have hu := (uInt256OfByteArray (I.calldata.readBytes 0 32)).val.isLt
  have hlt : (uInt256OfByteArray (I.calldata.readBytes 0 32)).toNat >>> 224 < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity)]
    exact hu
  simp only [wrap]
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt), Int.toNat_natCast]

theorem stepTerm_return00 (env : HEnv) (st : H.State) :
    stepTerm I env st (.base (.evmReturn (.imm 256 0) (.imm 256 0))) = .halt (.ends (.error (.stop .empty st.world))) :=
  rfl

theorem objAlloc_body {v : Nat} {ty_dst ty : Fe.Sonatina.Ty} {rest : List HStmt}
    {env : HEnv} {st : H.State} {o : BOut}
    (h : ExecBody S I env (⟨[(v, ty_dst)], .objAlloc ty⟩ :: rest) st o) :
    ∃ b off st', st'.world = st.world ∧ st'.heapReq = st.heapReq ∧
      st.blocks.size ≤ st'.blocks.size ∧ (∀ blk, blk < st.blocks.size → st'.blocks[blk]? = st.blocks[blk]?) ∧
      ExecBody S I (env.insert v (.ptr b off)) rest st' o := by
  cases h with
  | objAlloc _ _ _ _ hbv hr =>
    obtain rfl := bindVals_one hbv
    refine ⟨_, _, _, by simp [H.State.allocObj], by simp [H.State.allocObj], by simp [H.State.allocObj], fun blk hlt => by simp [H.State.allocObj, Array.getElem?_push_lt hlt], hr⟩
  | step hi => simp [stepInst] at hi
  | exit hi => simp [stepInst] at hi
  | ub hi => simp [stepInst] at hi
  | alloca hsi => cases hsi
  | malloc hsi => cases hsi
  | exhausted hsi => cases hsi
  | call hsi => cases hsi
  | callHalt hsi => cases hsi

theorem extractConst_body {W : W} {s : InterpState} {vRoot? : Option Nat} {vMsg : Nat} {cs : Fields}
    {fields : List Value} {hs : List H.Val} {b off : Nat} :
    ∀ {rest rest' : List HStmt} {seen : List Nat} {ex : List (Nat × Nat × Class)} {env : HEnv} {st : H.State}
      {o : BOut},
    takeExtracts vRoot? vMsg cs seen rest = some (ex, rest') →
    FieldsRel W s cs fields hs →
    env[vMsg]? = some (.agg hs) →
    (∀ vr, vRoot? = some vr → env[vr]? = some (.ptr b off)) →
    ExecBody S I env rest st o →
    ∃ env', ExecBody S I env' rest' st o ∧
      (∀ u, u ∈ seen → env'[u]? = env[u]?) ∧
      (∀ vr, vRoot? = some vr → env'[vr]? = some (.ptr b off)) ∧
      (∀ idx v c, (idx, v, c) ∈ ex → ∃ x h, fields[idx]? = some x ∧ env'[v]? = some h ∧ ValRel W s c x (some h))
  | rest, rest', seen, ex, env, st, o, htk, hfr, hmsg, hvr, hb => by
    cases rest with
    | nil =>
      simp only [takeExtracts, Option.some.injEq, Prod.mk.injEq] at htk
      obtain ⟨rfl, rfl⟩ := htk
      exact ⟨env, hb, fun _ _ => rfl, hvr, fun _ _ _ hm => by cases hm⟩
    | cons st0 rest1 =>
      cases st0 with
      | mk dsts inst =>
        rcases dsts with _ | ⟨⟨v, tv⟩, _ | _⟩
        · simp only [takeExtracts, Option.some.injEq, Prod.mk.injEq] at htk
          obtain ⟨rfl, rfl⟩ := htk
          exact ⟨env, hb, fun _ _ => rfl, hvr, fun _ _ _ hm => by cases hm⟩
        · cases inst with
          | extractConst agg idx =>
            cases agg with
            | imm =>
              simp only [takeExtracts, Option.some.injEq, Prod.mk.injEq] at htk
              obtain ⟨rfl, rfl⟩ := htk
              exact ⟨env, hb, fun _ _ => rfl, hvr, fun _ _ _ hm => by cases hm⟩
            | var v' =>
              unfold takeExtracts at htk
              split at htk
              · next hc =>
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Option.all_eq_true,
                  Bool.not_eq_true'] at hc
                obtain ⟨⟨⟨rfl, hnvm⟩, hnvr⟩, hnseen⟩ := hc
                cases hcs : cs.get? idx with
                | none => rw [hcs] at htk; cases htk
                | some c =>
                  rw [hcs] at htk
                  obtain ⟨⟨ex1, rest1'⟩, htk1, hpair⟩ := Option.map_eq_some_iff.mp htk
                  obtain ⟨rfl, rfl⟩ := hpair
                  obtain ⟨x, h, hx, hh, hrel⟩ := FieldsRel.get hfr hcs
                  have hstep : stepInst S.ctx I env st (.extractConst (.var v') idx) = .ok [h] st := by
                    simp only [stepInst, evalOp, hmsg, hh]
                  rcases body_cons rfl hb with ⟨vals, st1, env1, hi, hbv, hr1⟩ | ⟨e, hi, -⟩ | ⟨hi, -⟩
                  · rw [hstep] at hi
                    cases hi
                    obtain rfl := bindVals_one hbv
                    have hmsg1 : (env.insert v h)[v']? = some (.agg hs) := by
                      rw [insert_ne hnvm]; exact hmsg
                    have hvr1 : ∀ vr, vRoot? = some vr → (env.insert v h)[vr]? = some (.ptr b off) := by
                      intro vr hveq
                      have hne : v ≠ vr := Ne.symm (by simpa [hveq] using hnvr)
                      rw [insert_ne hne]; exact hvr vr hveq
                    obtain ⟨env', hb', hseen', hvr', hex'⟩ :=
                      extractConst_body htk1 hfr hmsg1 hvr1 hr1
                    refine ⟨env', hb', fun u hu => ?_, hvr', fun idx' v'' c' hm => ?_⟩
                    · rw [hseen' u (List.mem_cons_of_mem _ hu)]
                      exact insert_ne (fun he => by subst he; simp [hu] at hnseen)
                    · rcases List.mem_cons.mp hm with heq | hm
                      · cases heq
                        refine ⟨x, h, hx, ?_, hrel⟩
                        rw [hseen' v List.mem_cons_self]
                        exact Std.TreeMap.getElem?_insert_self
                      · exact hex' idx' v'' c' hm
                  · rw [hstep] at hi; cases hi
                  · rw [hstep] at hi; cases hi
              · cases htk
          | _ =>
            simp only [takeExtracts, Option.some.injEq, Prod.mk.injEq] at htk
            obtain ⟨rfl, rfl⟩ := htk
            exact ⟨env, hb, fun _ _ => rfl, hvr, fun _ _ _ hm => by cases hm⟩
        · simp only [takeExtracts, Option.some.injEq, Prod.mk.injEq] at htk
          obtain ⟨rfl, rfl⟩ := htk
          exact ⟨env, hb, fun _ _ => rfl, hvr, fun _ _ _ hm => by cases hm⟩

private theorem stepTerm_halt_only {I : ExecutionEnv} {env : HEnv} {st : H.State} {t : HTerm}
    (ht : t = .base (.evmReturn (.imm 256 0) (.imm 256 0)) ∨ t = .base .unreachable) :
    (∀ d, stepTerm I env st t ≠ .goto d) ∧ (∀ vs, stepTerm I env st t ≠ .ret vs) := by
  rcases ht with rfl | rfl
  · exact ⟨(fun _ h => by rw [stepTerm_return00] at h; cases h), (fun _ h => by rw [stepTerm_return00] at h; cases h)⟩
  · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem operand_beq_eq {o : Fe.Sonatina.Operand} {n : Nat} (h : (o == .var n) = true) : o = .var n := by
  cases o with
  | var m =>
    have hmn : m = n := by
      simpa [BEq.beq, Fe.Sonatina.instBEqOperand.beq] using h
    subst hmn; rfl
  | imm => cases h

private theorem decodeArgsOk_rel {W : W} {s : InterpState} {vRoot? : Option Nat} {b off id : Nat}
    {env : HEnv} (hvr : ∀ vr, vRoot? = some vr → env[vr]? = some (.ptr b off)) :
    ∀ {ps : List ParamRec} {os : List Fe.Sonatina.Operand} {vs : List H.Val},
      decodeArgsOk vRoot? ps os = true → os.mapM (evalOp env) = some vs →
      vs.length = ps.length ∧
      ∀ (j : Nat) p x, ps[j]? = some p → vs[j]? = some x →
        InputRel W s #[.ref (.cell id [])] #[] p x
  | [], [], vs, _, hos => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hos
    subst hos; exact ⟨rfl, fun _ _ _ h => by simp at h⟩
  | p :: ps, o :: os, vs, hok, hos => by
    simp only [decodeArgsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hp0, hcls⟩, ho⟩, hrest⟩ := hok
    cases hvr? : vRoot? with
    | none => rw [hvr?] at ho; cases ho
    | some vr =>
      rw [hvr?] at ho
      have ho' : o = .var vr := operand_beq_eq ho
      subst ho'
      simp only [List.mapM_cons, evalOp, hvr vr hvr?] at hos
      cases hm : os.mapM (evalOp env) with
      | none => rw [hm] at hos; cases hos
      | some vs' =>
        rw [hm] at hos
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hos
        subst hos
        obtain ⟨hl, hr⟩ := decodeArgsOk_rel hvr hrest hm
        refine ⟨by simp [hl], fun j p' x' hp' hx' => ?_⟩
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp' hx'
          subst hp' hx'
          simp only [InputRel, hp0, hcls]
          exact ⟨.ref (.cell id []), rfl, rfl⟩
        | succ j => exact hr j p' x' (by simpa using hp') (by simpa using hx')
  | [], _ :: _, _, hok, _ => by simp [decodeArgsOk] at hok
  | _ :: _, [], _, hok, _ => by simp [decodeArgsOk] at hok

private theorem armArgsOk_rel {P : Program} {arm : ArmPlan} {W : W} {s : InterpState}
    {vRoot? : Option Nat} {ex : List (Nat × Nat × Class)} {cv : List (Nat × Nat)} {b off : Nat}
    {args : Array Value} {refs : Array (Nat × Ref)} {env : HEnv}
    (hvr : ∀ vr, vRoot? = some vr → env[vr]? = some (.ptr b off))
    (hex : ∀ (j fieldIdx : Nat), arm.decode.isSome = true → arm.argFields[j]? = some fieldIdx →
      ∀ v c, ex.find? (·.1 == fieldIdx) = some (fieldIdx, v, c) →
        ∃ (a : Value) (h : H.Val), args[j]? = some a ∧ env[v]? = some h ∧ ValRel W s c a (some h))
    (hcv : ∀ q ∈ cv, env[q.1]? = some (.int 256 (((UInt256.ofNat I.code.size).toNat + q.2) % wordMod)))
    (heff : ∀ q e, arm.effects.find? (·.provider == q) = some e →
      ∃ ref, (refs.find? (·.1 == q)).map (·.2) = some ref ∧ EffectRefRel I P e ref) :
    ∀ {ps : List ParamRec} {os : List Fe.Sonatina.Operand} {vs : List H.Val},
      armArgsOk P arm vRoot? ex cv ps os = true → os.mapM (evalOp env) = some vs →
      vs.length = ps.length ∧
      ∀ (j : Nat) p x, ps[j]? = some p → vs[j]? = some x → InputRel W s args refs p x
  | [], [], vs, _, hos => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hos
    subst hos; exact ⟨rfl, fun _ _ _ h => by simp at h⟩
  | p :: ps, o :: os, vs, hok, hos => by
    simp only [armArgsOk, Bool.and_eq_true] at hok
    obtain ⟨h1, hrest⟩ := hok
    have hop : ∃ v, evalOp env o = some v ∧ InputRel W s args refs p v := by
      unfold armArgOk at h1
      cases hin : p.input <;> simp only [hin] at h1
      · next j =>
        simp only [Bool.and_eq_true] at h1
        obtain ⟨hdec, h1⟩ := h1
        cases hfield : arm.argFields[j]? with
        | none => rw [hfield] at h1; simp at h1
        | some fieldIdx =>
          rw [hfield] at h1; dsimp only at h1
          cases hfind : ex.find? (·.1 == fieldIdx) with
          | none => rw [hfind] at h1; simp at h1
          | some p3 =>
            rcases p3 with ⟨idx', v, c⟩
            rw [hfind] at h1; dsimp only at h1
            have hidx : idx' = fieldIdx := by simpa using (List.find?_some hfind)
            subst idx'
            simp only [decide_eq_true_eq, Bool.and_eq_true] at h1
            obtain ⟨hcls, ho⟩ := h1
            have ho' : o = .var v := operand_beq_eq ho
            subst ho'
            obtain ⟨a, h, ha, hv, hrel⟩ := hex j fieldIdx hdec hfield v c hfind
            exact ⟨h, by simp [evalOp, hv], by simp [InputRel, hin, hcls]; exact ⟨a, ha, hrel⟩⟩
      · next q =>
        cases hfe : arm.effects.find? (·.provider == q) with
        | none => rw [hfe] at h1; simp at h1
        | some e =>
          rw [hfe] at h1
          obtain ⟨ref, href, hrel⟩ := heff q e hfe
          cases hs : e.source <;> simp only [hs] at h1
          case contractField index =>
            cases hfs : fieldSlot? P index with
            | none =>
              rw [hfs] at h1; dsimp only at h1
              cases hco : codeField? P index with
              | none => rw [hco] at h1; cases h1
              | some offC =>
                rw [hco] at h1; dsimp only at h1
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                obtain ⟨hcls, ho⟩ := h1
                cases o with
                | imm => cases ho
                | var x =>
                  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
                  obtain ⟨q', hq', rfl, hn⟩ := ho
                  have href' : ref = .host .code (codeAddr I offC) none := by
                    unfold EffectRefRel at hrel; rw [hs] at hrel; exact hrel.2.2 offC hco
                  have haddr : codeAddr I offC = ((UInt256.ofNat I.code.size).toNat + q'.2) % wordMod := by
                    unfold codeAddr; congr 1; omega
                  simp only [InputRel, hin]
                  exact ⟨.int 256 (codeAddr I offC), by rw [haddr]; exact hcv q' hq',
                    ⟨ref, href, by subst href'; rw [hcls]; exact ⟨rfl, rfl, rfl, rfl⟩⟩⟩
            | some spa =>
              rcases spa with ⟨sp, a⟩
              rw [hfs] at h1; dsimp only at h1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
              obtain ⟨hcls, ho⟩ := h1
              have ho' : o = .imm 256 a := by
                cases o with
                | var => cases ho
                | imm w n =>
                  have hwn : w = 256 ∧ n = a := by
                    simpa [BEq.beq, Fe.Sonatina.instBEqOperand.beq] using ho
                  rcases hwn with ⟨rfl, rfl⟩; rfl
              subst ho'
              have href' : ref = .host sp a none := by
                unfold EffectRefRel at hrel; rw [hs] at hrel; exact hrel.2.1 sp a hfs
              simp only [InputRel, hin]
              exact ⟨.int 256 a, rfl, ⟨ref, href, by subst href'; rw [hcls]; exact ⟨rfl, rfl, rfl, rfl⟩⟩⟩
          case rootProvider =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            obtain ⟨hcls, ho⟩ := h1
            cases hvr? : vRoot? with
            | none => rw [hvr?] at ho; cases ho
            | some vr =>
              rw [hvr?] at ho
              have ho' : o = .var vr := operand_beq_eq ho
              subst ho'
              obtain ⟨cid, rfl⟩ : ∃ cid, ref = .cell cid [] := by
                unfold EffectRefRel at hrel; rw [hs] at hrel; exact hrel.2
              simp only [InputRel, hin]
              exact ⟨.ptr b off, by simp [evalOp, hvr vr hvr?], ⟨.cell cid [], href, by rw [hcls]; rfl⟩⟩
          case usesParam => cases h1
    obtain ⟨v0, hv0, hin0⟩ := hop
    simp only [List.mapM_cons, hv0] at hos
    cases hm : os.mapM (evalOp env) with
    | none => rw [hm] at hos; cases hos
    | some vs' =>
      rw [hm] at hos
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hos
      subst hos
      obtain ⟨hl, hr⟩ := armArgsOk_rel hvr hex hcv heff hrest hm
      refine ⟨by simp [hl], fun j p' x' hp' hx' => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp' hx'
        subst hp' hx'
        exact hin0
      | succ j => exact hr j p' x' (by simpa using hp') (by simpa using hx')
  | [], _ :: _, _, hok, _ => by simp [armArgsOk] at hok
  | _ :: _, [], _, hok, _ => by simp [armArgsOk] at hok

private theorem retArgsOk_rel {W : W} {s : InterpState} {vRoot? : Option Nat}
    {vRes? : Option (Nat × Class)} {b off id : Nat} {result : Value} {env : HEnv}
    (hvr : ∀ vr, vRoot? = some vr → env[vr]? = some (.ptr b off))
    (hres : ∀ v c, vRes? = some (v, c) → ∃ h, env[v]? = some h ∧ ValRel W s c result (some h)) :
    ∀ {ps : List ParamRec} {os : List Fe.Sonatina.Operand} {vs : List H.Val},
      retArgsOk vRoot? vRes? ps os = true → os.mapM (evalOp env) = some vs →
      vs.length = ps.length ∧
      ∀ (j : Nat) p x, ps[j]? = some p → vs[j]? = some x →
        InputRel W s #[.ref (.cell id []), result] #[] p x
  | [], [], vs, _, hos => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hos
    subst hos; exact ⟨rfl, fun _ _ _ h => by simp at h⟩
  | p :: ps, o :: os, vs, hok, hos => by
    simp only [retArgsOk, Bool.and_eq_true] at hok
    obtain ⟨h1, hrest⟩ := hok
    have hop : ∃ v, evalOp env o = some v ∧ InputRel W s #[.ref (.cell id []), result] #[] p v := by
      unfold retArgOk at h1
      cases hin : p.input <;> simp only [hin] at h1
      · next i =>
        cases i with
        | zero =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          obtain ⟨hcls, ho⟩ := h1
          cases hvr? : vRoot? with
          | none => rw [hvr?] at ho; cases ho
          | some vr =>
            rw [hvr?] at ho
            have ho' : o = .var vr := operand_beq_eq ho
            subst ho'
            exact ⟨.ptr b off, by simp [evalOp, hvr vr hvr?], by simp [InputRel, hin, hcls]; rfl⟩
        | succ i' =>
          cases i' with
          | zero =>
            cases hvs : vRes? with
            | none => rw [hvs] at h1; simp at h1
            | some vc =>
              rw [hvs] at h1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
              obtain ⟨hcls, ho⟩ := h1
              have ho' : o = .var vc.1 := operand_beq_eq ho
              subst ho'
              obtain ⟨h, hv, hrel⟩ := hres vc.1 vc.2 hvs
              exact ⟨h, by simp [evalOp, hv], by simp [InputRel, hin, hcls]; exact hrel⟩
          | succ => cases h1
      · cases h1
    obtain ⟨v0, hv0, hin0⟩ := hop
    simp only [List.mapM_cons, hv0] at hos
    cases hm : os.mapM (evalOp env) with
    | none => rw [hm] at hos; cases hos
    | some vs' =>
      rw [hm] at hos
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hos
      subst hos
      obtain ⟨hl, hr⟩ := retArgsOk_rel hvr hres hrest hm
      refine ⟨by simp [hl], fun j p' x' hp' hx' => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp' hx'
        subst hp' hx'
        exact hin0
      | succ j => exact hr j p' x' (by simpa using hp') (by simpa using hx')
  | [], _ :: _, _, hok, _ => by simp [retArgsOk] at hok
  | _ :: _, [], _, hok, _ => by simp [retArgsOk] at hok

private theorem recvTail_sim {P : Program} {fns : List FnRec} {arm : ArmPlan}
    {vRoot? : Option Nat} {vRes? : Option (Nat × Class)} {stmts : List HStmt} {term : HTerm}
    {W : W} {s : InterpState} {wW : World} {st : H.State} {env : HEnv} {b off id : Nat}
    {result : Value} {bo : BOut} {out : H.Outcome} {regionLen : Nat} {creations : List (String × ByteArray)}
    {used : Nat}
    (hok : recvTailOk P S.module fns arm vRoot? vRes? stmts term used = true)
    (hvr : ∀ vr, vRoot? = some vr → env[vr]? = some (.ptr b off))
    (hres : ∀ v c, vRes? = some (v, c) → ∃ h, env[v]? = some h ∧ ValRel W s c result (some h))
    (hrel : StRel W s wW st)
    (hused : W.req0 + W.spent ≤ used)
    (hb : ExecBody S I env stmts st bo)
    (hfin : (∃ env' st', bo = .cont env' st' ∧ stepTerm I env' st' term = .halt out) ∨ bo = .halt out) :
    ∃ e, ((match arm.returnValue with
        | some returnValue => do
          let _ ← callFunc P (specHost regionLen creations) returnValue #[.ref (.cell id []), result]
          malformed s!"{arm.name}: `return_value` returned"
        | none => liftHost (Fe.M.stop ByteArray.empty) : InterpM Fe.EVM.Env World Empty).run s).run.exec I wW =
        some (.error e) ∧ OutMatches out e := by
  cases hrv : arm.returnValue with
  | none =>
    simp only [recvTailOk, hrv] at hok
    split at hok <;> try (first | cases hok | contradiction)
    cases hb
    rcases hfin with ⟨env', st', hcont, ht⟩ | hh
    · cases hcont
      rw [stepTerm_return00] at ht
      cases ht
      exact ⟨.stop .empty wW, by simp, ⟨_, rfl, .stop hrel.world⟩⟩
    · cases hh
  | some ret =>
    simp only [recvTailOk, hrv] at hok
    rcases stmts with _ | ⟨⟨dsts, inst⟩, _ | _⟩ <;> try simp at hok
    cases dsts with
    | cons => simp at hok
    | nil =>
      cases inst with
      | base bi =>
        cases bi with
        | call gRet opsRet =>
          cases term with
          | base bt =>
            cases bt with
            | unreachable =>
              simp only at hok
              cases hrec : recOf fns gRet with
              | none => rw [hrec] at hok; cases hok
              | some rRet =>
                rw [hrec] at hok
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
                obtain ⟨⟨⟨⟨⟨⟨hfid, har⟩, hargs⟩, hnoEC1⟩, hno⟩, hbud⟩, hchk⟩ := hok
                have hsym := recOf_symbol hrec
                have hsim := checkFn_soundB hchk (mem_closureP P _ fns rRet) S rfl _ hfid regionLen creations I
                have hbd : budgetOf (computeBudgets P S.module (closureP P S.module fns rRet)) rRet.symbol > 0 →
                    W.req0 + W.spent + budgetOf (computeBudgets P S.module (closureP P S.module fns rRet)) rRet.symbol <
                      Fe.Sonatina.H.heapBudget := fun _ => by omega
                rcases body_call hb with ⟨vs, vals', st', env'', hvs, hc, -, -⟩ | ⟨vs, out', hvs, hc, ho'⟩
                · exact absurd hc (noRet_sound hno)
                · cases ho'
                  have hout : out' = out := by
                    rcases hfin with ⟨_, _, hcont, _⟩ | hh
                    · cases hcont
                    · cases hh; rfl
                  subst hout
                  rw [← hsym] at hc
                  obtain ⟨hl, hin⟩ := retArgsOk_rel (W := W) (s := s) (id := id) (result := result) hvr hres hargs hvs
                  have hargsRel : ArgsRel W s rRet #[.ref (.cell id []), result] #[] vs :=
                    ⟨by simp [har], hl, hin, fun _ _ h => by simp at h⟩
                  obtain ⟨e', hex, hm⟩ := (hsim _ _ _ hc W s wW _ #[] [] hbd hargsRel.toB (fun _ i a hi ha ref href => by
                  cases i with
                  | zero => simp at ha; subst ha; cases href; rfl
                  | succ i1 =>
                    cases i1 with
                    | zero => simp [hi] at hnoEC1
                    | succ _ => simp at ha) hrel).2 _ rfl quietB_nil
                  exact ⟨e', exec_bind_exit (callFunc_exitsWith hex), hm⟩
            | _ => simp at hok
          | _ => simp at hok
        | _ => simp at hok
      | _ => simp at hok

private theorem armAndTail_sim {P : Program} {fns : List FnRec} {arm : ArmPlan}
    {vRoot? : Option Nat} {ex : List (Nat × Nat × Class)} {cv : List (Nat × Nat)} {stmts : List HStmt} {term : HTerm}
    {W : W} {s : InterpState} {wW : World} {st : H.State} {env : HEnv} {b off id : Nat}
    {args : Array Value} {refs : Array (Nat × Ref)} {bo : BOut} {out : H.Outcome}
    {regionLen : Nat} {creations : List (String × ByteArray)} {used : Nat}
    (hok : recvArmAndTailOk P S.module fns arm vRoot? ex cv stmts term used = true)
    (hused : W.req0 + W.spent ≤ used)
    (hvr : ∀ vr, vRoot? = some vr → env[vr]? = some (.ptr b off))
    (hex : ∀ (j fieldIdx : Nat), arm.decode.isSome = true → arm.argFields[j]? = some fieldIdx →
      ∀ v c, ex.find? (·.1 == fieldIdx) = some (fieldIdx, v, c) →
        ∃ (a : Value) (h : H.Val), args[j]? = some a ∧ env[v]? = some h ∧ ValRel W s c a (some h))
    (hcv : ∀ q ∈ cv, env[q.1]? = some (.int 256 (((UInt256.ofNat I.code.size).toNat + q.2) % wordMod)))
    (heff : ∀ q e, arm.effects.find? (·.provider == q) = some e →
      ∃ ref, (refs.find? (·.1 == q)).map (·.2) = some ref ∧ EffectRefRel I P e ref)
    (heffsOk : EffectsOk refs)
    (hsz : args.size = (if arm.decode.isSome then arm.argFields.size else 0))
    (hrel : StRel W s wW st)
    (hb : ExecBody S I env stmts st bo)
    (hfin : (∃ env' st', bo = .cont env' st' ∧ stepTerm I env' st' term = .halt out) ∨ bo = .halt out) :
    ∃ e, ((do
        let result ← callFunc P (specHost regionLen creations) arm.func args refs
        match arm.returnValue with
        | some returnValue => do
          let _ ← callFunc P (specHost regionLen creations) returnValue #[.ref (.cell id []), result]
          malformed s!"{arm.name}: `return_value` returned"
        | none => liftHost (Fe.M.stop ByteArray.empty) : InterpM Fe.EVM.Env World Empty).run s).run.exec I wW =
        some (.error e) ∧ OutMatches out e := by
  cases stmts with
  | nil => simp [recvArmAndTailOk] at hok
  | cons st0 rest =>
    cases st0 with
    | mk resArm inst =>
      cases inst with
      | base bi =>
        cases bi with
        | call gArm opsArm =>
          simp only [recvArmAndTailOk] at hok
          cases hrec : recOf fns gArm with
          | none => rw [hrec] at hok; cases hok
          | some rArm =>
            rw [hrec] at hok
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
            obtain ⟨⟨⟨⟨⟨⟨hfid, har⟩, hargs⟩, hnoEC⟩, hbud⟩, hchk⟩, htail⟩ := hok
            have hsym := recOf_symbol hrec
            have hsim := checkFn_soundB hchk (mem_closureP P _ fns rArm) S rfl _ hfid regionLen creations I
            have hbd : budgetOf (computeBudgets P S.module (closureP P S.module fns rArm)) rArm.symbol > 0 →
                W.req0 + W.spent + budgetOf (computeBudgets P S.module (closureP P S.module fns rArm)) rArm.symbol <
                  Fe.Sonatina.H.heapBudget := fun _ => by omega
            rcases body_call hb with ⟨vs, vals', st', env'', hvs, hc, hbv, hr⟩ | ⟨vs, out', hvs, hc, ho'⟩
            · obtain ⟨hl, hin⟩ := armArgsOk_rel (W := W) (s := s) hvr hex hcv heff hargs hvs
              have hargsRel : ArgsRel W s rArm args refs vs := ⟨hsz.trans har.symm, hl, hin, heffsOk⟩
              rw [← hsym] at hc
              obtain ⟨W', result, s', w', hW, hsp', hkeep, hret, hvrel, hrel'⟩ :=
                (hsim _ _ _ hc W s wW args refs [] hbd hargsRel.toB (fun _ i a hi ha => by
                have hlt : i < (if arm.decode.isSome then arm.argFields.size else 0) := by
                  have hsz' := (Array.getElem?_eq_some_iff.mp ha).1; rw [hargsRel.1, har] at hsz'; exact hsz'
                have hm := List.all_eq_true.mp hnoEC i (List.mem_range.mpr hlt)
                simp [hi] at hm) hrel).1 _ _ rfl
              have hused' : W'.req0 + W'.spent ≤ used + budgetOf (computeBudgets P S.module (closureP P S.module fns rArm)) rArm.symbol := by
                have hrq : W'.req0 = W.req0 := hW.2.2.2.2.1; omega
              have hvr' : ∀ vr, vRoot? = some vr → env[vr]? = some (.ptr b off) := hvr
              cases hretC : rArm.ret with
              | erased =>
                rw [hretC] at htail
                cases resArm with
                | cons _ l => cases l <;> simp at htail
                | nil =>
                  obtain ⟨rfl, rfl⟩ := bindVals_nil_iff hbv
                  obtain ⟨e, hx, hm⟩ := recvTail_sim (W := W') (s := s') (id := id) (result := result)
                    htail hvr' (fun _ _ h => by cases h) hrel' hused' hr hfin
                  exact ⟨e, by rw [exec_bind_ok (callFunc_returnsTo hret), hx], hm⟩
              | _ =>
                all_goals
                  rw [hretC] at htail
                  rcases resArm with _ | ⟨⟨vRes, tvRes⟩, _ | _⟩ <;> try (simp at htail; done)
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.all_eq_true] at htail
                  obtain ⟨⟨_, hnvr⟩, htail⟩ := htail
                  cases vals' with
                  | nil => unfold bindVals at hbv; simp at hbv
                  | cons h0 hs0 =>
                    cases hs0 with
                    | cons => unfold bindVals at hbv; simp at hbv
                    | nil =>
                      obtain rfl := bindVals_one hbv
                      have hvr'' : ∀ vr, vRoot? = some vr → (env.insert vRes h0)[vr]? = some (.ptr b off) := by
                        intro vr hveq
                        have hne : vRes ≠ vr := Ne.symm (by simpa [hveq] using hnvr)
                        rw [insert_ne hne]; exact hvr vr hveq
                      have hvRes : ∀ v c, some (vRes, rArm.ret) = some (v, c) →
                          ∃ h, (env.insert vRes h0)[v]? = some h ∧ ValRel W' s' c result (some h) := by
                        intro v c hvc
                        cases hvc
                        refine ⟨h0, Std.TreeMap.getElem?_insert_self, ?_⟩
                        simpa [← hretC] using hvrel
                      rw [← hretC] at htail
                      obtain ⟨e, hx, hm⟩ := recvTail_sim (W := W') (s := s') (id := id) (result := result)
                        htail hvr'' hvRes hrel' hused' hr hfin
                      exact ⟨e, by rw [exec_bind_ok (callFunc_returnsTo hret), hx], hm⟩
            · cases ho'
              have hout : out' = out := by
                rcases hfin with ⟨_, _, hcont, _⟩ | hh
                · cases hcont
                · cases hh; rfl
              subst hout
              obtain ⟨hl, hin⟩ := armArgsOk_rel (W := W) (s := s) hvr hex hcv heff hargs hvs
              have hargsRel : ArgsRel W s rArm args refs vs := ⟨hsz.trans har.symm, hl, hin, heffsOk⟩
              rw [← hsym] at hc
              obtain ⟨e, hex', hm⟩ := (hsim _ _ _ hc W s wW args refs [] hbd hargsRel.toB (fun _ i a hi ha => by
                have hlt : i < (if arm.decode.isSome then arm.argFields.size else 0) := by
                  have hsz' := (Array.getElem?_eq_some_iff.mp ha).1; rw [hargsRel.1, har] at hsz'; exact hsz'
                have hm := List.all_eq_true.mp hnoEC i (List.mem_range.mpr hlt)
                simp [hi] at hm) hrel).2 _ rfl quietB_nil
              exact ⟨e, exec_bind_exit (callFunc_exitsWith hex'), hm⟩
        | _ => simp [recvArmAndTailOk] at hok
      | _ => simp [recvArmAndTailOk] at hok

/-- The addresses of immutable fields: each `x` holds the length of the code plus its immediate, the variables in `avoid`
    keep their values, and the rest runs on in the same state. -/
private theorem codeAddrs_body {term : BOut} :
    ∀ {stmts : List HStmt} {avoid : List Nat} {env : HEnv} {st : H.State}, ExecBody S I env stmts st term →
      ∃ env', ExecBody S I env' (takeCodeAddrs avoid stmts).2 st term ∧ (∀ u ∈ avoid, env'[u]? = env[u]?) ∧
        ∀ q ∈ (takeCodeAddrs avoid stmts).1,
          env'[q.1]? = some (.int 256 (((UInt256.ofNat I.code.size).toNat + q.2) % wordMod))
  | stmts, avoid, env, st, hb => by
    unfold takeCodeAddrs
    split
    · next s ts x tx s' n rest =>
      split
      · next hc =>
        obtain ⟨rfl, hs, hx⟩ := hc
        have hstep1 : stepInst S.ctx I env st (.base (.evm .codeSize [])) =
            .ok [.int 256 (UInt256.ofNat I.code.size).toNat] st := by
          simp [stepInst, Fe.Sonatina.H.evmH, Fe.Sonatina.EvmOp.arity, Fe.Sonatina.EvmOp.memFree,
            Fe.Sonatina.H.liftFe, Fe.Sonatina.EvmOp.run, Fe.EVM.codesize, Fe.Sonatina.word,
            Fe.Sonatina.H.ofSonatina]
        rcases body_cons rfl hb with ⟨vals, st1, env1, hi, hbv, hr1⟩ | ⟨e, hi, -⟩ | ⟨hi, -⟩
        · rw [hstep1] at hi
          cases hi
          obtain rfl := bindVals_one hbv
          have hstep2 : stepInst S.ctx I (env.insert s' (.int 256 (UInt256.ofNat I.code.size).toNat)) st
              (.base (.bin .add (.var s') (.imm 256 n))) =
              .ok [.int 256 (((UInt256.ofNat I.code.size).toNat + n) % wordMod)] st := by
            rw [stepInst_bin (bits := 256) (p := (UInt256.ofNat I.code.size).toNat) (q := n) rfl
              (by simp [evalOp]) (by simp [evalOp])]
            congr 2
          rcases body_cons rfl hr1 with ⟨vals, st1, env1, hi, hbv, hr2⟩ | ⟨e, hi, -⟩ | ⟨hi, -⟩
          · rw [hstep2] at hi
            cases hi
            obtain rfl := bindVals_one hbv
            obtain ⟨env', hb', hkeep, hcv⟩ := codeAddrs_body (avoid := x :: avoid) hr2
            refine ⟨env', hb', fun u hu => ?_, fun q hq => ?_⟩
            · rw [hkeep u (List.mem_cons_of_mem _ hu), insert_ne (fun he => hx (by rw [he]; exact hu)),
                insert_ne (fun he => hs (by rw [he]; exact hu))]
            · rcases List.mem_cons.mp hq with rfl | hq
              · rw [hkeep _ List.mem_cons_self]
                exact Std.TreeMap.getElem?_insert_self
              · exact hcv q hq
          · rw [hstep2] at hi; cases hi
          · rw [hstep2] at hi; cases hi
        · rw [hstep1] at hi; cases hi
        · rw [hstep1] at hi; cases hi
      · exact ⟨env, hb, fun _ _ => rfl, fun _ h => by cases h⟩
    · exact ⟨env, hb, fun _ _ => rfl, fun _ h => by cases h⟩
termination_by stmts => stmts.length

private theorem codeArmTail_sim {P : Program} {fns : List FnRec} {arm : ArmPlan}
    {vRoot? : Option Nat} {ex : List (Nat × Nat × Class)} {stmts : List HStmt} {term : HTerm}
    {W : W} {s : InterpState} {wW : World} {st : H.State} {env : HEnv} {b off id : Nat}
    {args : Array Value} {refs : Array (Nat × Ref)} {bo : BOut} {out : H.Outcome}
    {regionLen : Nat} {creations : List (String × ByteArray)} {used : Nat}
    (hok : recvCodeArmTailOk P S.module fns arm vRoot? ex stmts term used = true)
    (hused : W.req0 + W.spent ≤ used)
    (hvr : ∀ vr, vRoot? = some vr → env[vr]? = some (.ptr b off))
    (hex : ∀ (j fieldIdx : Nat), arm.decode.isSome = true → arm.argFields[j]? = some fieldIdx →
      ∀ v c, ex.find? (·.1 == fieldIdx) = some (fieldIdx, v, c) →
        ∃ (a : Value) (h : H.Val), args[j]? = some a ∧ env[v]? = some h ∧ ValRel W s c a (some h))
    (heff : ∀ q e, arm.effects.find? (·.provider == q) = some e →
      ∃ ref, (refs.find? (·.1 == q)).map (·.2) = some ref ∧ EffectRefRel I P e ref)
    (heffsOk : EffectsOk refs)
    (hsz : args.size = (if arm.decode.isSome then arm.argFields.size else 0))
    (hrel : StRel W s wW st)
    (hb : ExecBody S I env stmts st bo)
    (hfin : (∃ env' st', bo = .cont env' st' ∧ stepTerm I env' st' term = .halt out) ∨ bo = .halt out) :
    ∃ e, ((do
        let result ← callFunc P (specHost regionLen creations) arm.func args refs
        match arm.returnValue with
        | some returnValue => do
          let _ ← callFunc P (specHost regionLen creations) returnValue #[.ref (.cell id []), result]
          malformed s!"{arm.name}: `return_value` returned"
        | none => liftHost (Fe.M.stop ByteArray.empty) : InterpM Fe.EVM.Env World Empty).run s).run.exec I wW =
        some (.error e) ∧ OutMatches out e := by
  obtain ⟨env₁, hb₁, hkeep, hcv⟩ := codeAddrs_body (avoid := vRoot?.toList ++ ex.map (·.2.1)) hb
  refine armAndTail_sim (b := b) (off := off) (cv := (takeCodeAddrs (vRoot?.toList ++ ex.map (·.2.1)) stmts).1) hok hused
    (fun vr h => ?_) (fun j fieldIdx hd hj v c hf => ?_) hcv heff heffsOk hsz hrel hb₁ hfin
  · rw [hkeep vr (by simp [h])]
    exact hvr vr h
  · obtain ⟨a, h, ha, hv, hr⟩ := hex j fieldIdx hd hj v c hf
    exact ⟨a, h, ha, by
      rw [hkeep v (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hf, rfl⟩))]; exact hv, hr⟩

private theorem decodeAndRest_sim {P : Program} {fns : List FnRec} {arm : ArmPlan}
    {vRoot? : Option Nat} {stmts : List HStmt} {term : HTerm}
    {s : InterpState} {wW : World} {st : H.State} {env : HEnv} {b off id : Nat}
    {bo : BOut} {out : H.Outcome} {regionLen : Nat} {creations : List (String × ByteArray)}
    (hok : recvDecodeAndRestOk P S.module fns arm vRoot? stmts term = true)
    (heffAll : ∀ e ∈ arm.effects.toList, recvEffectOk P e = true)
    (hvr : ∀ vr, vRoot? = some vr → env[vr]? = some (.ptr b off))
    (hrel : StRel {} s wW st)
    (hb : ExecBody S I env stmts st bo)
    (hfin : (∃ env' st', bo = .cont env' st' ∧ stepTerm I env' st' term = .halt out) ∨ bo = .halt out) :
    ∃ e, ((do
        let args ← match arm.decode with
          | some decode => do
            let .agg fields ← callFunc P (specHost regionLen creations) decode #[.ref (.cell id [])]
              | malformed s!"{arm.name}: decoded message is no struct"
            arm.argFields.mapM fun field => expectSome s!"{arm.name}: no field {field}" fields[field]?
          | none => pure #[]
        let effects ← entryEffects P (specHost regionLen creations) arm.effects
        let result ← callFunc P (specHost regionLen creations) arm.func args effects
        match arm.returnValue with
        | some returnValue => do
          let _ ← callFunc P (specHost regionLen creations) returnValue #[.ref (.cell id []), result]
          malformed s!"{arm.name}: `return_value` returned"
        | none => liftHost (Fe.M.stop ByteArray.empty) : InterpM Fe.EVM.Env World Empty).run s).run.exec I wW =
        some (.error e) ∧ OutMatches out e := by
  cases hdec : arm.decode with
  | none =>
    simp only [recvDecodeAndRestOk, hdec] at hok
    obtain ⟨refs, s₁, heffs, hkeep₁, heffOk, heffRel⟩ := entryEffects_exec (regionLen := regionLen) (creations := creations) heffAll (I := I) s wW
    obtain ⟨e, hx, hm⟩ := codeArmTail_sim (W := {}) (s := s₁) (id := id) (args := #[]) (refs := refs)
      hok (by simp) hvr (fun _ _ h => by simp [hdec] at h) heffRel heffOk (by simp [hdec]) (hrel.keepCells hkeep₁) hb hfin
    exact ⟨e, by simp only [pure_bind, exec_bind_ok heffs]; exact hx, hm⟩
  | some dec =>
    simp only [recvDecodeAndRestOk, hdec] at hok
    rcases stmts with _ | ⟨⟨resDec, inst⟩, rest⟩
    · simp at hok
    · cases inst with
      | base bi =>
        cases bi with
        | call gDec opsDec =>
          simp only at hok
          cases hrec : recOf fns gDec with
          | none => rw [hrec] at hok; cases hok
          | some rDec =>
            rw [hrec] at hok
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
            obtain ⟨⟨⟨⟨⟨hfid, har⟩, hargs⟩, hbud⟩, hchk⟩, hrest⟩ := hok
            have hsym := recOf_symbol hrec
            have hsim := checkFn_soundB hchk (mem_closureP P _ fns rDec) S rfl _ hfid regionLen creations I
            have hbd : budgetOf (computeBudgets P S.module (closureP P S.module fns rDec)) rDec.symbol > 0 →
                ({} : W).req0 + ({} : W).spent + budgetOf (computeBudgets P S.module (closureP P S.module fns rDec)) rDec.symbol <
                  Fe.Sonatina.H.heapBudget := fun _ => by simpa using hbud
            rcases body_call hb with ⟨vs, vals', st', env'', hvs, hc, hbv, hr⟩ | ⟨vs, out', hvs, hc, ho'⟩
            · obtain ⟨hl, hin⟩ := decodeArgsOk_rel (W := {}) (s := s) (id := id) hvr hargs hvs
              have hargsRel : ArgsRel {} s rDec #[.ref (.cell id [])] #[] vs :=
                ⟨by simp [har], hl, hin, fun _ _ h => by simp at h⟩
              rw [← hsym] at hc
              obtain ⟨W₁, v_msg, s₁, w₁, hW₁, hsp₁, hkeep₁, hret, hvrel, hrel₁⟩ :=
                (hsim _ _ _ hc {} s wW _ #[] [] hbd hargsRel.toB (fun _ i a _ ha ref href => by cases i with | zero => simp at ha; subst ha; cases href; rfl | succ _ => simp at ha) hrel).1 _ _ rfl
              have hused₁ : W₁.req0 + W₁.spent ≤ budgetOf (computeBudgets P S.module (closureP P S.module fns rDec)) rDec.symbol := by
                have hrq : W₁.req0 = ({} : W).req0 := hW₁.2.2.2.2.1; simp at hrq hsp₁; omega
              cases hretC : rDec.ret with
              | erased =>
                rw [hretC] at hrest
                cases resDec with
                | cons => simp at hrest
                | nil =>
                  simp only [Bool.and_eq_true] at hrest
                  obtain ⟨⟨hempty, haggOk⟩, harmOk⟩ := hrest
                  obtain ⟨rfl, rfl⟩ := bindVals_nil_iff hbv
                  obtain ⟨fields, rfl⟩ := aggRetOk_sound haggOk hret
                  have hempty' : arm.argFields = #[] := Array.isEmpty_iff.mp hempty
                  have hmap : ((arm.argFields.mapM fun field =>
                      expectSome s!"{arm.name}: no field {field}" fields[field]? :
                        InterpM Fe.EVM.Env World (Array Value)).run s₁).run.exec I w₁ =
                      some (.ok (.ok (#[], s₁), w₁)) := by
                    simp [hempty']
                  obtain ⟨refs, s₂, heffs, hkeep₂, heffOk, heffRel⟩ :=
                    entryEffects_exec (regionLen := regionLen) (creations := creations) heffAll (I := I) s₁ w₁
                  obtain ⟨e, hx, hm⟩ := codeArmTail_sim (W := W₁) (s := s₂) (id := id) (args := #[]) (refs := refs)
                    harmOk hused₁ hvr (fun _ _ _ h => by rw [hempty'] at h; cases h) heffRel heffOk (by rw [hdec, hempty']; simp) (hrel₁.keepCells hkeep₂) hr hfin
                  exact ⟨e, by rw [exec_bind_ok (callFunc_returnsTo hret), exec_bind_ok hmap, exec_bind_ok heffs]; exact hx, hm⟩
              | agg cs =>
                rw [hretC] at hrest
                rcases resDec with _ | ⟨⟨vMsg, tvMsg⟩, _ | _⟩ <;> try (simp at hrest; done)
                simp only [Bool.and_eq_true, Option.all_eq_true, List.all_eq_true, Array.mem_toList_iff] at hrest
                obtain ⟨⟨hnvr, hallFields⟩, htk⟩ := hrest
                cases htk' : takeExtracts vRoot? vMsg cs [] rest with
                | none => rw [htk'] at htk; cases htk
                | some p =>
                  obtain ⟨ex, rest'⟩ := p
                  rw [htk'] at htk
                  cases vals' with
                  | nil => unfold bindVals at hbv; simp at hbv
                  | cons hMsg hs0 =>
                    cases hs0 with
                    | cons => unfold bindVals at hbv; simp at hbv
                    | nil =>
                      obtain rfl := bindVals_one hbv
                      rw [hretC] at hvrel
                      obtain ⟨fields, hsMsg, rfl, hmsgEq, hfr⟩ := ValRel.agg_inv hvrel
                      cases hmsgEq
                      have hmsgEnv : (env.insert vMsg (.agg hsMsg))[vMsg]? = some (.agg hsMsg) :=
                        Std.TreeMap.getElem?_insert_self
                      have hvr1 : ∀ vr, vRoot? = some vr → (env.insert vMsg (.agg hsMsg))[vr]? = some (.ptr b off) := by
                        intro vr hveq
                        have hne : vMsg ≠ vr := Ne.symm (by simpa [hveq] using hnvr)
                        rw [insert_ne hne]; exact hvr vr hveq
                      obtain ⟨env', hr', -, hvr', hex'⟩ := extractConst_body htk' hfr hmsgEnv hvr1 hr
                      have hmap : ∃ args : Array Value,
                          ((arm.argFields.mapM fun field =>
                            expectSome s!"{arm.name}: no field {field}" fields[field]? :
                              InterpM Fe.EVM.Env World (Array Value)).run s₁).run.exec I w₁ =
                            some (.ok (.ok (args, s₁), w₁)) ∧
                          args.size = arm.argFields.size ∧
                          ∀ (j fieldIdx : Nat), arm.argFields[j]? = some fieldIdx →
                            ∃ a, args[j]? = some a ∧ fields[fieldIdx]? = some a := by
                        have hlist : ∀ l : List Nat, (∀ f ∈ l, (cs.get? f).isSome = true) →
                            ∃ xs : List Value, l.mapM (fun f => fields[f]?) = some xs ∧
                              xs.length = l.length ∧
                              ∀ (j f : Nat), l[j]? = some f → ∃ a, xs[j]? = some a ∧ fields[f]? = some a := by
                          intro l
                          induction l with
                          | nil => intro _; exact ⟨[], rfl, rfl, fun _ _ h => by simp at h⟩
                          | cons f l ih =>
                            intro hf
                            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hf f List.mem_cons_self)
                            obtain ⟨x, -, hx, -, -⟩ := FieldsRel.get hfr hc
                            obtain ⟨xs, hxs, hl, hget⟩ := ih (fun g hg => hf g (List.mem_cons_of_mem _ hg))
                            have hx' : fields[f]? = some x := by simpa using hx
                            refine ⟨x :: xs, by simp [List.mapM_cons, hx', hxs], by simp [hl], fun j g hj => ?_⟩
                            cases j with
                            | zero => simp at hj; subst hj; exact ⟨x, rfl, hx'⟩
                            | succ j => exact hget j g (by simpa using hj)
                        obtain ⟨xs, hxs, hlen, hget⟩ := hlist arm.argFields.toList (fun f hf => hallFields f (by simpa using hf))
                        refine ⟨xs.toArray, ?_, by simpa using hlen, fun j f hj => by simpa using hget j f (by simpa using hj)⟩
                        have hm1 : arm.argFields.mapM (fun field => expectSome s!"{arm.name}: no field {field}" fields[field]?) =
                            (pure xs.toArray : InterpM Fe.EVM.Env World (Array Value)) := by
                          rw [array_mapM_option hxs (fun f _ y hy => by simp [hy])]
                        rw [hm1]
                        rfl
                      obtain ⟨args, hmapExec, hargsSz, hargsIdx⟩ := hmap
                      obtain ⟨refs, s₂, heffs, hkeep₂, heffOk, heffRel⟩ :=
                        entryEffects_exec (regionLen := regionLen) (creations := creations) heffAll (I := I) s₁ w₁
                      have hexArm : ∀ (j fieldIdx : Nat), arm.decode.isSome = true → arm.argFields[j]? = some fieldIdx →
                          ∀ v c, ex.find? (·.1 == fieldIdx) = some (fieldIdx, v, c) →
                            ∃ (a : Value) (h : H.Val), args[j]? = some a ∧ env'[v]? = some h ∧ ValRel W₁ s₂ c a (some h) := by
                        intro j fieldIdx _ hj v c hfind
                        obtain ⟨a, ha, hfa⟩ := hargsIdx j fieldIdx hj
                        obtain ⟨x, h, hfx, hv, hrel⟩ := hex' fieldIdx v c (List.mem_of_find?_eq_some hfind)
                        have hfx' : fields[fieldIdx]? = some x := by simpa using hfx
                        rw [hfa] at hfx'; cases hfx'
                        exact ⟨a, h, ha, hv, ValRel.mono (W.le_refl W₁) (hkeep₂.weakenG W₁) _ hrel⟩
                      obtain ⟨e, hx, hm⟩ := codeArmTail_sim (W := W₁) (s := s₂) (id := id) (args := args) (refs := refs)
                        htk hused₁ hvr' hexArm heffRel heffOk (by simp [hdec, hargsSz]) (hrel₁.keepCells hkeep₂) hr' hfin
                      exact ⟨e, by rw [exec_bind_ok (callFunc_returnsTo hret), exec_bind_ok hmapExec, exec_bind_ok heffs]; exact hx, hm⟩
              | _ => rw [hretC] at hrest; rcases resDec with _ | ⟨_, _ | _⟩ <;> simp at hrest
            · cases ho'
              have hout : out' = out := by
                rcases hfin with ⟨_, _, hcont, _⟩ | hh
                · cases hcont
                · cases hh; rfl
              subst hout
              obtain ⟨hl, hin⟩ := decodeArgsOk_rel (W := {}) (s := s) (id := id) hvr hargs hvs
              have hargsRel : ArgsRel {} s rDec #[.ref (.cell id [])] #[] vs :=
                ⟨by simp [har], hl, hin, fun _ _ h => by simp at h⟩
              rw [← hsym] at hc
              obtain ⟨e, hex', hm⟩ := (hsim _ _ _ hc {} s wW _ #[] [] hbd hargsRel.toB (fun _ i a _ ha ref href => by cases i with | zero => simp at ha; subst ha; cases href; rfl | succ _ => simp at ha) hrel).2 _ rfl quietB_nil
              exact ⟨e, exec_bind_exit (callFunc_exitsWith hex'), hm⟩
        | _ => simp at hok
      | _ => simp at hok

private theorem recvDecode_term_shape {P : Program} {M : HModule} {fns : List FnRec} {arm : ArmPlan}
    {vRoot? : Option Nat} {stmts : List HStmt} {term : HTerm}
    (hok : recvDecodeAndRestOk P M fns arm vRoot? stmts term = true) :
    term = .base (.evmReturn (.imm 256 0) (.imm 256 0)) ∨ term = .base .unreachable := by
  have htail : ∀ {vR? vRes? rs used}, recvTailOk P M fns arm vR? vRes? rs term used = true →
      term = .base (.evmReturn (.imm 256 0) (.imm 256 0)) ∨ term = .base .unreachable := by
    intro vR? vRes? rs used ht
    unfold recvTailOk at ht
    split at ht
    · exact .inl rfl
    · exact .inr rfl
    · cases ht
  have harm : ∀ {vR? ex rs used}, recvCodeArmTailOk P M fns arm vR? ex rs term used = true →
      term = .base (.evmReturn (.imm 256 0) (.imm 256 0)) ∨ term = .base .unreachable := by
    intro vR? ex rs used ha
    unfold recvCodeArmTailOk at ha
    generalize takeCodeAddrs _ _ = q at ha
    unfold recvArmAndTailOk at ha
    dsimp only at ha
    split at ha
    · split at ha
      · simp only [Bool.and_eq_true] at ha
        have ha2 := ha.2
        split at ha2
        · exact htail ha2
        · simp only [Bool.and_eq_true] at ha2
          exact htail ha2.2
        · cases ha2
      · cases ha
    · cases ha
  unfold recvDecodeAndRestOk at hok
  split at hok
  · exact harm hok
  · split at hok
    · split at hok
      · simp only [Bool.and_eq_true] at hok
        have hok2 := hok.2
        split at hok2
        · simp only [Bool.and_eq_true] at hok2
          exact harm hok2.2
        · simp only [Bool.and_eq_true] at hok2
          have hok3 := hok2.2
          split at hok3
          · exact harm hok3
          · cases hok3
        · cases hok2
      · cases hok
    · cases hok

/-- B5 / S6: every run of an arm's ABI function `recvOk` accepts, from a state related to the spec's, halts (it
    never returns), and as the arm's entry ends: with an exit related to `armEntry`'s.  Never `ub`, never
    `exhausted`. -/
theorem recv_sim {P : Program} {fns : List FnRec} {i : Nat} {w : String} (hok : recvOk P S.module fns i w = true)
    {arm : ArmPlan} (harm : P.contract.runtime.arms[i]? = some arm) {st : H.State} {o : FOut}
    (h : ExecFunc S I w [] st o) {s : InterpState} {wW : World} (hrel : StRel {} s wW st) (regionLen : Nat)
    (creations : List (String × ByteArray)) :
    ∃ out, o = .halt out ∧ ∃ e, (((armEntry P (specHost regionLen creations) arm).run s).run).exec I wW =
      some (.error e) ∧ OutMatches out e := by
  unfold recvOk at hok
  rw [harm] at hok
  simp only [Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff] at hok
  obtain ⟨⟨⟨hroot, heff⟩, -⟩, hok⟩ := hok
  have heff' : ∀ e ∈ arm.effects.toList, recvEffectOk P e = true := fun e he => heff e (by simpa using he)
  rw [armEntry_eq]
  cases hf : S.module.func? w with
  | none => simp [hf] at hok
  | some f =>
  simp only [hf] at hok
  cases hs : entryStart? f arm.payable with
  | none => simp [hs] at hok
  | some bC =>
  simp only [hs] at hok
  cases hb : f.block? bC with
  | none => simp [hb] at hok
  | some blk =>
  simp only [hb] at hok
  cases blk with
  | mk id phis stmts term =>
  cases phis with
  | cons => simp at hok
  | nil =>
    simp only at hok
    obtain ⟨e₀, env, he, hr⟩ := func_mk hf h
    have hg := exec_payGuard (I := I) arm.payable regionLen creations s wW
    rcases entryStart_run hs he hr with ⟨hpay, hn, ho⟩ | ⟨hpay, env', prev, hr'⟩
    · subst ho
      have hx : (((payGuard arm.payable (specHost regionLen creations)).run s).run).exec I wW =
          some (.error (.revert .empty)) := by rw [hg]; simp [hpay, hn]
      exact ⟨_, rfl, _, exec_bind_exit hx, ⟨_, rfl, .revert _⟩⟩
    · have hgok : (((payGuard arm.payable (specHost regionLen creations)).run s).run).exec I wW =
          some (.ok (.ok ((), s), wW)) := by
        simp only [hg, show ¬(arm.payable = false ∧ I.weiValue.toNat ≠ 0) from fun ⟨h1, h2⟩ => h2 (hpay h1),
          ite_false]
      rw [exec_bind_ok hgok]
      obtain ⟨id_r, s₁, hro, hkeep_r⟩ := rootObject_exec_cell hroot (I := I) s wW
      rw [exec_bind_ok hro]
      have hterm_shape := recvDecode_term_shape hok
      rcases blocks_noPhis hb rfl hr' with ⟨env₂, st₂, d, hbody, ht, _⟩ | ⟨env₂, st₂, vals, hbody, ht, _⟩ |
          ⟨env₂, st₂, out, hbody, ht, ho⟩ | ⟨out, hbody, ho⟩
      · have hno := stepTerm_halt_only (I := I) (env := env₂) (st := st₂) hterm_shape
        exact absurd ht (hno.1 d)
      · have hno := stepTerm_halt_only (I := I) (env := env₂) (st := st₂) hterm_shape
        exact absurd ht (hno.2 vals)
      · have ⟨b0, off0, env₁, st₁, hrel₁, hvr, hbody'⟩ :
            ∃ b0 off0 env₁ st₁, StRel {} s₁ wW st₁ ∧
              (∀ vr, (takeObjAlloc stmts).1 = some vr → env₁[vr]? = some (.ptr b0 off0)) ∧
              ExecBody S I env₁ (takeObjAlloc stmts).2 st₁ (.cont env₂ st₂) := by
          unfold takeObjAlloc
          split
          · obtain ⟨b0, off0, st₁, hw1, hq1, hsz1, hbl1, hb1⟩ := objAlloc_body hbody
            exact ⟨b0, off0, _, st₁,
              (hrel.keepCells hkeep_r).keepBlocks hw1 hq1 hsz1 hbl1,
              fun vr h => by cases h; exact Std.TreeMap.getElem?_insert_self, hb1⟩
          · exact ⟨0, 0, env', st, hrel.keepCells hkeep_r, fun vr h => by simp at h, hbody⟩
        obtain ⟨e, hx, hm⟩ := decodeAndRest_sim (id := id_r) hok heff' hvr hrel₁ hbody' (.inl ⟨env₂, st₂, rfl, ht⟩)
        exact ⟨out, ho, e, hx, hm⟩
      · have ⟨b0, off0, env₁, st₁, hrel₁, hvr, hbody'⟩ :
            ∃ b0 off0 env₁ st₁, StRel {} s₁ wW st₁ ∧
              (∀ vr, (takeObjAlloc stmts).1 = some vr → env₁[vr]? = some (.ptr b0 off0)) ∧
              ExecBody S I env₁ (takeObjAlloc stmts).2 st₁ (.halt out) := by
          unfold takeObjAlloc
          split
          · obtain ⟨b0, off0, st₁, hw1, hq1, hsz1, hbl1, hb1⟩ := objAlloc_body hbody
            exact ⟨b0, off0, _, st₁,
              (hrel.keepCells hkeep_r).keepBlocks hw1 hq1 hsz1 hbl1,
              fun vr h => by cases h; exact Std.TreeMap.getElem?_insert_self, hb1⟩
          · exact ⟨0, 0, env', st, hrel.keepCells hkeep_r, fun vr h => by simp at h, hbody⟩
        obtain ⟨e, hx, hm⟩ := decodeAndRest_sim (id := id_r) hok heff' hvr hrel₁ hbody' (.inr rfl)
        exact ⟨out, ho, e, hx, hm⟩

/-- The block the dispatch goes on in runs the arm `armOf` picks: it reverts with no data when `armOf` picks none, and
    `armBlockOk` accepts it for the arm `armOf` picks otherwise. -/
theorem dispatch_block {P : Program} {M : HModule} {plan : Plan} {f : HFunc} {bD : Nat}
    {cases : List (Fe.Sonatina.Operand × Nat)} (hd : defaultOk P M plan f bD = true)
    (hcs : casesOk P M plan f cases = true) (hcf : CalldataFits I) :
    (armOf P I.calldata = none ∧ revertEmpty f (if (UInt256.ofNat I.calldata.size).toNat < 4 then bD
        else ((cases.find? fun x => immKey x.1 == selH I).map (·.2)).getD bD) = true) ∨
      ∃ i, armOf P I.calldata = some i ∧ armBlockOk P M plan f i (if (UInt256.ofNat I.calldata.size).toNat < 4 then bD
        else ((cases.find? fun x => immKey x.1 == selH I).map (·.2)).getD bD) = true := by
  have hsz : (UInt256.ofNat I.calldata.size).toNat = I.calldata.size :=
    UInt256.toNat_ofNat_of_lt (Nat.lt_trans hcf (by decide))
  have htl : ∀ (q : ArmPlan → Bool),
      P.contract.runtime.arms.toList.findIdx? q = P.contract.runtime.arms.findIdx? q := by
    intro q
    obtain ⟨l⟩ := P.contract.runtime.arms
    simp
  -- the default block runs the fallback arm, or reverts when there is none
  have hdef : (P.contract.runtime.arms.findIdx? (·.fallback) = none ∧ revertEmpty f bD = true) ∨
      ∃ i, P.contract.runtime.arms.findIdx? (·.fallback) = some i ∧ armBlockOk P M plan f i bD = true := by
    unfold defaultOk at hd
    rw [htl] at hd
    cases hfb : P.contract.runtime.arms.findIdx? (·.fallback) with
    | none => rw [hfb] at hd; exact .inl ⟨rfl, hd⟩
    | some i => rw [hfb] at hd; exact .inr ⟨i, rfl, hd⟩
  simp only [casesOk, Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff, htl] at hcs
  obtain ⟨hc1, hc2⟩ := hcs
  unfold armOf
  simp only [hsz]
  by_cases hlt : I.calldata.size < 4
  · simp only [hlt, ite_true]
    exact hdef
  · simp only [hlt, ite_false]
    rw [← selH_eq]
    cases hfind : cases.find? (fun x => immKey x.1 == selH I) with
    | some x =>
      obtain ⟨hx, hkx⟩ := List.find?_some hfind |> fun h => (⟨List.mem_of_find?_eq_some hfind, h⟩ : _ ∧ _)
      have h1 := hc1 x hx
      split at h1
      · rename_i k hxk
        simp only [immKey, hxk, beq_iff_eq] at hkx
        subst hkx
        split at h1
        · rename_i i hi
          refine .inr ⟨i, by simp [hi], ?_⟩
          simpa using h1
        · cases h1
      · cases h1
    | none =>
      have hnone : (P.contract.runtime.arms.findIdx? fun a => !a.fallback && a.selector == some (selH I)) = none := by
        rw [Array.findIdx?_eq_none_iff]
        intro a ha
        cases hpa : (!a.fallback && a.selector == some (selH I))
        · rfl
        exfalso
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpa
        obtain ⟨hfa, hsa⟩ := hpa
        have h2 := hc2 a ha
        simp only [hfa, Bool.false_or, hsa, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h2
        obtain ⟨-, y, hy, hky⟩ := h2
        split at hky
        · rename_i k' hyk
          have := List.find?_eq_none.mp hfind y hy
          simp [immKey, hyk] at this
          simp at hky
          exact this hky
        · cases hky
      rw [hnone]
      exact hdef

/-- An H exit related to the spec's, by a spec entry that ends with it: the model's run ends as H's does. -/
theorem specEntry_exit {m : InterpM Fe.EVM.Env World Empty} {w : World} {e : Exit World}
    (h : ((m.run {}).run).exec I w.reserved = some (.error e)) : (specEntry m).exec I w = some (.error e) := by
  simp [specEntry, Fe.M.exec_bind, exec_reserve, h]

/-- **B4 and B5 against `HRefinesFe`**: the runtime section `runtimeOk` accepts refines the model of `P` on the calls
    that pick no arm the plan leaves out, for any symbol tables, region lengths and creations. -/
theorem runtimeOk_sound {P : Program} {M : HModule} {ei er : String} {plan : Plan} (hok : runtimeOk P M er plan = true)
    (si sr : List (String × Nat × Nat)) (initLen runtimeLen : Nat) (creations : List (String × ByteArray)) :
    HRefinesFe (Object.ofModule M ei er si sr) (feModel P initLen runtimeLen creations)
      (fun I => CalldataFits I ∧ plan.Covers P I) := by
  intro I σ A feed out _ ⟨hcf, hcov⟩ hrun
  unfold Object.Runtime at hrun
  simp only [runtimeOk, Bool.and_eq_true] at hok
  obtain ⟨-, hok⟩ := hok
  cases hf : M.func? er with
  | none => simp [hf] at hok
  | some f =>
  cases hroot : runtimeRoot? f with
  | none => simp [hf, hroot] at hok
  | some p =>
  obtain ⟨bD, cases⟩ := p
  simp only [hf, hroot, Option.bind_some, Option.map_some, Bool.and_eq_true] at hok
  obtain ⟨hd, hcs⟩ := hok
  have hk : ∀ x ∈ cases, ∃ k, x.1 = .imm 32 k := by
    intro x hx
    simp only [casesOk, Bool.and_eq_true, List.all_eq_true] at hcs
    have := hcs.1 x hx
    split at this
    · rename_i k hxk; exact ⟨k, hxk⟩
    · cases this
  have hrel : StRel ({} : W) {} (World.init σ A feed).reserved (H.State.init (World.init σ A feed)) :=
    StRel.init σ A feed
  obtain ⟨e₀, env, he, hr⟩ := func_mk (P := ⟨M, er, sr⟩) hf hrun
  obtain ⟨env', prev, hB⟩ := root_run hroot hk he hr
  have hmodel : ∀ e, (((armRun P (specHost runtimeLen creations) (armOf P I.calldata)).run {}).run).exec I
      (World.init σ A feed).reserved = some (.error e) →
      ((feModel P initLen runtimeLen creations).runtime.exec I (World.init σ A feed)) = some (.error e) := by
    intro e h
    exact specEntry_exit (by rw [runtime_exec_armOf P runtimeLen creations hcf]; exact h)
  rcases dispatch_block hd hcs hcf with ⟨hnone, hrev⟩ | ⟨i, hi, hblk⟩
  · have ho := revertEmpty_run hrev hB
    cases ho
    refine ⟨_, rfl, ?_⟩
    rw [hmodel (.revert .empty) (by rw [hnone]; simp [armRun])]
    exact .exit _
  · have hiu : i ∉ plan.uncovered := hcov i hi
    unfold armBlockOk at hblk
    simp only [hiu, decide_false, Bool.false_or] at hblk
    cases hw : callArm? f _ with
    | none => rw [hw] at hblk; cases hblk
    | some w =>
    rw [hw] at hblk
    cases harm : P.contract.runtime.arms[i]? with
    | none => simp [recvOk, harm] at hblk
    | some arm =>
    unfold callArm? at hw
    split at hw
    · rename_i id w' hbw
      cases hw
      have hnever : ∀ {vs vals st'}, ([] : List Fe.Sonatina.Operand).mapM (evalOp env') = some vs →
          ¬ExecFunc (⟨M, er, sr⟩ : HSection) I w vs (H.State.init (World.init σ A feed)) (.ret vals st') := by
        intro vs vals st' hvs hc
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs
        subst hvs
        obtain ⟨_, h1, -⟩ := recv_sim (S := ⟨M, er, sr⟩) hblk harm hc hrel runtimeLen creations
        cases h1
      rcases blocks_noPhis hbw rfl hB with ⟨env₂, st₂, d, hbody, ht, _⟩ | ⟨env₂, st₂, vals, hbody, ht, _⟩ |
          ⟨env₂, st₂, out', hbody, ht, _⟩ | ⟨out', hbody, ho⟩
      · rcases body_call hbody with ⟨vs, vals', st', env'', hvs, hc, -, -⟩ | ⟨vs, out'', hvs, hc, ho'⟩
        · exact absurd hc (hnever hvs)
        · cases ho'
      · rcases body_call hbody with ⟨vs, vals', st', env'', hvs, hc, -, -⟩ | ⟨vs, out'', hvs, hc, ho'⟩
        · exact absurd hc (hnever hvs)
        · cases ho'
      · rcases body_call hbody with ⟨vs, vals', st', env'', hvs, hc, -, -⟩ | ⟨vs, out'', hvs, hc, ho'⟩
        · exact absurd hc (hnever hvs)
        · cases ho'
      · rcases body_call hbody with ⟨vs, vals', st', env'', hvs, hc, -, -⟩ | ⟨vs, out'', hvs, hc, ho'⟩
        · exact absurd hc (hnever hvs)
        · cases ho'
          cases ho
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs
          subst hvs
          obtain ⟨out₁, hout₁, e, hx, x, rfl, hxe⟩ :=
            recv_sim (S := ⟨M, er, sr⟩) hblk harm hc hrel runtimeLen creations
          cases hout₁
          refine ⟨_, rfl, ?_⟩
          rw [hmodel e (by rw [hi]; simpa [armRun, harm] using hx)]
          exact hxe.endsAs
    · cases hw

end Sound

end Fe.Link2
