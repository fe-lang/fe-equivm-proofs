import Fe.Sonatina.Link2.EntryTests
import Fe.Sonatina.Link2.FoldTests

/-!
# Comparisons, aggregates, arithmetic, casts and calldata reads against hazards (tips T4c5, T4c6, T4c8)

C3 (`cmpOk`, `Link2/Ops.lean`) on Holder's program (corpus v25 `top265-O0/WETH9/Holder`, `EntryTests.lean`'s
fixtures): `checked_frame_end`, whose statement 2 is `define 5 = binary (comp gt) 3 4` of two `u256`s, which the plan
holds in U values 0 and 2, and which U computes as `v5 = cmp gt v0 v2`.  The body branches on it, so the checker refuses
the whole plan (more than one block); the statement is decided alone, through the dispatcher (`stmtOk`), from the
checker's state with its operands defined.

- Accepted: the comparison, the result a `bool` held in the fresh `v5`.
- Refused, each a change to one thing the check reads: another U comparison (another order, the signed one, the
  operands swapped); operands of a signed class, of two classes, of the `bool` class for an order; an operand not yet
  defined; the result in a U value already bound, in one the plan does not hold it in, or of another width.

C7 (`aggOk`) on `impl_CallData__new`, whose statement 1 is `define 1 = aggregateMake CallData [v0]`, `v0 = 0` held as the
immediate `0`, carried by U's `v1 = agg.make T [0]`:

- Accepted: the whole plan (`checkFns`, so `FuncSim`), and the statement alone, the aggregate of its type's class.
- Refused: U's field another value, the field of another class or not defined, fewer or more fields, a `zero.T` field,
  the aggregate in a U value already bound or one the plan does not hold it in.

The aggregate fold (`aggFoldOk`) on `input`, whose statement 0 is `define 1 = call impl_CallData__new()`, which the
evaluator computes; U calls the function, so the fold is a synthetic instruction, `v0 = agg.make T [0]`:

- Accepted: the value defined, of its type's class.
- Refused: another constant, an immediate of another width, a U value for the field, the aggregate in a U value already
  bound or one the plan does not hold it in.

C4 (`arithOk`) on `checked_frame_end`'s statement 3 of block 4, `define 9 = binary (sub wrapping) 7 8` of two `u256`s
held in U values 2 and 0, carried by U's `v12 = sub v2 v0`:

- Accepted: the subtraction, of the operands' class, in the fresh `v12`.
- Refused: operands of another class than their type's; U's `add` for N's `sub`; N's checked `sub` (C5's, not C4's).

C10 (`castOk`): `<u64 as IntWord>::from_word`, `define 1 = call __bitcast<u256, u64>(0)`, carried by U's
`v2 = trunc v0 i64`; `<usize as IntWord>::from_word` and `::to_word` (a `bitcast` and a `scalarCast` of the same width)
carried by nothing; `<u64 as IntWord>::to_word`'s `define 2 = scalarCast 1 u256` (a hand plan: `1` held in `v3`, `2`
in `v5`), against U's `v5 = zext v3 i256`, and with its source made an `i256`:

- Accepted: the three plans whole (`checkFns`, so `FuncSim`); the truncation; `zext` of the `u64`, `sext` of the `i256`.
- Refused: `sext` of an unsigned value, `zext` of a signed one, `trunc` to more bits; the `u256` to `u64` carried by
  nothing (the plan holding the result where it holds the word).

C2's builtins that read the call (`envOk`), on hand plans: `<CallData as ByteSource>::word_at`'s statement 3,
`define 5 = call calldataload(4)`, `4` held in `v6`, carried by `v7 = evm_calldata_load v6`; `::size`'s statement 0,
`define 2 = call calldatasize()`, carried by `v1 = evm_calldata_size`:

- Accepted: both, the result a `u256` in the fresh U value.
- Refused: `calldataload` of another operand (a U value, an immediate); `calldatasize` carried by a `calldataload`.
-/

namespace Fe.Link2.Holder

open Fe.IR Fe.Sem Fe.Sonatina Fe.Sonatina.H

/-- `checked_frame_end`'s plan. -/
def cfeRec : FnRec := records.checked_frame_end

/-- `checked_frame_end`'s body. -/
def cfeBody : Body := Reader.bodyOf P (cfeRec.func?.getD 0)

/-- U's comparison (by default the one U has: `v5 = cmp gt v0 v2`). -/
def cfeCmp (op : Fe.Sonatina.CmpOp := .gt) (x : Fe.Sonatina.Operand := .var 0) (y : Fe.Sonatina.Operand := .var 2)
    (dst : Nat × Fe.Sonatina.Ty := (5, .int 1)) : HStmt :=
  ⟨[dst], .base (.cmp op x y)⟩

/-- The checker's state at the comparison: its operands defined, `u256`s (by default), their U values bound. -/
def atCmp (c : Class := .word 256 false) (c' : Class := c) : Abs := ⟨[(3, c), (4, c')], [0, 2], {}, [], 0, []⟩

/-- The comparison statement from the state `a`, against `i`, through the dispatcher. -/
def cfeCmpOk (a : Abs := atCmp) (i : HStmt := cfeCmp) : Option Abs :=
  stmtOk P [] cfeBody cfeRec a (Reader.stmtAt cfeBody 2) [i]

/-! ## Accepted -/

/-- The comparison: the result defined, a `bool`, its U value bound. -/
theorem accept_cmp :
    cfeCmpOk = some ⟨[(5, .word 1 false), (3, .word 256 false), (4, .word 256 false)], [5, 0, 2], {}, [], 0, []⟩ := by
  decide +kernel

/-! ## Hazards -/

/-- U compares the other way (`lt`): refused. -/
theorem reject_otherOrder : cfeCmpOk (i := cfeCmp .lt) = none := by
  decide +kernel

/-- U compares as signed (`sgt`) operands of an unsigned class: refused. -/
theorem reject_signedCmp : cfeCmpOk (i := cfeCmp .sgt) = none := by
  decide +kernel

/-- U swaps the operands: refused. -/
theorem reject_swapped : cfeCmpOk (i := cfeCmp (x := .var 2) (y := .var 0)) = none := by
  decide +kernel

/-- The operands are of a signed class, which U compares unsigned (`gt`): refused. -/
theorem reject_signedClass : cfeCmpOk (a := atCmp (.word 256 true)) = none := by
  decide +kernel

/-- The operands are of two classes: refused. -/
theorem reject_twoClasses : cfeCmpOk (a := atCmp (.word 256 false) (.word 128 false)) = none := by
  decide +kernel

/-- The operands are `bool`s, which have no order: refused. -/
theorem reject_boolOrder : cfeCmpOk (a := atCmp (.word 1 false)) = none := by
  decide +kernel

/-- An operand is not defined yet: refused. -/
theorem reject_undefined : cfeCmpOk (a := ⟨[(3, .word 256 false)], [0, 2], {}, [], 0, []⟩) = none := by
  decide +kernel

/-- The result is bound to a U value already bound (an operand's): refused. -/
theorem reject_rebound : cfeCmpOk (i := cfeCmp (dst := (0, .int 1))) = none := by
  decide +kernel

/-- The result is bound to a U value the plan does not hold it in: refused. -/
theorem reject_otherResult : cfeCmpOk (i := cfeCmp (dst := (6, .int 1))) = none := by
  decide +kernel

/-- The result is a word, not an `i1`: refused. -/
theorem reject_wideResult : cfeCmpOk (i := cfeCmp (dst := (5, .int 256))) = none := by
  decide +kernel

/-! ## C7: aggregates -/

/-- `impl_CallData__new`'s plan: statement 0 `define 0 = 0` (a fold, held as the immediate `0`), statement 1 `define 1 =
    aggregateMake CallData [v0]`, carried by U's `v1 = agg.make T [0]`. -/
def cdnRec : FnRec := records.impl_CallData__new

/-- `impl_CallData__new`'s body. -/
def cdnBody : Body := Reader.bodyOf P (cdnRec.func?.getD 0)

/-- U's instruction for statement 1, as U has it. -/
def cdnU : HStmt := (((irU.module.func? cdnRec.symbol).bind fun f => f.block? 1).bind (·.body.head?)).getD default

/-- The aggregate type of U's `agg.make`. -/
def cdnT : Fe.Sonatina.Ty :=
  match cdnU.inst with
  | .aggMake T _ => T
  | _ => .int 1

/-- An `agg.make` of `cdnT` (by default U's: `v1 = agg.make T [0]`). -/
def cdnAgg (args : List AggArg := [.op (.imm 256 0)]) (dst : Nat := 1) : HStmt := ⟨[(dst, cdnT)], .aggMake cdnT args⟩

/-- The checker's state at statement 1: the field defined (a `u256` by default), no U value bound. -/
def atAgg (c : Class := .word 256 false) (dU : List Nat := []) : Abs := ⟨[(0, c)], dU, {}, [], 0, []⟩

/-- Statement 1 from the state `a`, against `i`, through the dispatcher. -/
def cdnAggOk (a : Abs := atAgg) (i : HStmt := cdnAgg) : Option Abs :=
  stmtOk P [] cdnBody cdnRec a (Reader.stmtAt cdnBody 1) [i]

/-- `cdnAgg`'s default is U's instruction. -/
theorem cdnU_eq : (cdnU == cdnAgg) = true := by
  decide +kernel

/-- The whole plan is accepted, so it simulates its body. -/
theorem accept_newCallData : checkFns P irU.module [cdnRec] = true := by
  decide +kernel

theorem newCallData_sim : FuncSim P irU.module cdnRec :=
  checkFn_sound accept_newCallData List.mem_cons_self

/-- The aggregate: defined, of its type's class, its U value bound. -/
theorem accept_agg :
    cdnAggOk = some ⟨[(1, .agg (.cons (.word 256 false) .nil)), (0, .word 256 false)], [1], {}, [], 0, []⟩ := by
  decide +kernel

/-- U builds the aggregate of another value than the field's: refused. -/
theorem reject_otherField : cdnAggOk (i := cdnAgg [.op (.imm 256 1)]) = none := by
  decide +kernel

/-- The field is of another class than the aggregate's field: refused. -/
theorem reject_fieldClass : cdnAggOk (a := atAgg (.word 128 false)) = none := by
  decide +kernel

/-- The field is not defined yet: refused. -/
theorem reject_fieldUndefined : cdnAggOk (a := ⟨[], [], {}, [], 0, []⟩) = none := by
  decide +kernel

/-- U builds an aggregate of no field, or of two: refused. -/
theorem reject_fieldCount :
    cdnAggOk (i := cdnAgg []) = none ∧ cdnAggOk (i := cdnAgg [.op (.imm 256 0), .op (.imm 256 0)]) = none := by
  decide +kernel

/-- U's field is a `zero.T`, not the field's operand: refused. -/
theorem reject_zeroField : cdnAggOk (i := cdnAgg [.zero cdnT]) = none := by
  decide +kernel

/-- The aggregate is bound to a U value already bound: refused. -/
theorem reject_aggRebound : cdnAggOk (a := atAgg (dU := [1])) = none := by
  decide +kernel

/-- The aggregate is bound to a U value the plan does not hold it in: refused. -/
theorem reject_aggOtherResult : cdnAggOk (i := cdnAgg (dst := 2)) = none := by
  decide +kernel

/-! ## The aggregate fold -/

/-- `input`'s plan: statement 0 `define 1 = call impl_CallData__new()`, which the evaluator computes (the aggregate of
    `0`); U calls the function, `v0 = call impl_CallData__new()`. -/
def inRec : FnRec := records.input

/-- `input`'s body. -/
def inBody : Body := Reader.bodyOf P (inRec.func?.getD 0)

/-- Statement 0 from the state `a`, against `i` (by default the fold: `v0 = agg.make T [0]`), through the dispatcher. -/
def inFoldOk (a : Abs := ⟨[], [], {}, [], 0, []⟩) (i : HStmt := cdnAgg (dst := 0)) : Option Abs :=
  stmtOk P [] inBody inRec a (Reader.stmtAt inBody 0) [i]

/-- The call computed, carried by the aggregate of its value's immediate: defined, its U value bound. -/
theorem accept_aggFold : inFoldOk = some ⟨[(1, .agg (.cons (.word 256 false) .nil))], [0], {}, [], 0, []⟩ := by
  decide +kernel

/-- U builds the aggregate of another constant: refused. -/
theorem reject_foldOtherConst : inFoldOk (i := cdnAgg [.op (.imm 256 1)] 0) = none := by
  decide +kernel

/-- U's field is an immediate of another width: refused. -/
theorem reject_foldWidth : inFoldOk (i := cdnAgg [.op (.imm 128 0)] 0) = none := by
  decide +kernel

/-- U's field is a U value, not an immediate: refused. -/
theorem reject_foldVar : inFoldOk (a := ⟨[], [3], {}, [], 0, []⟩) (i := cdnAgg [.op (.var 3)] 0) = none := by
  decide +kernel

/-- The aggregate is bound to a U value already bound: refused. -/
theorem reject_foldRebound : inFoldOk (a := ⟨[], [0], {}, [], 0, []⟩) = none := by
  decide +kernel

/-- The aggregate is bound to a U value the plan does not hold it in: refused. -/
theorem reject_foldOtherResult : inFoldOk (i := cdnAgg (dst := 1)) = none := by
  decide +kernel

/-! ## C4: wrapping arithmetic -/

/-- `checked_frame_end`'s statement 3 of block 4, `define 9 = binary (sub wrapping) 7 8`, its operator `op`. -/
def cfeSub (op : Fe.IR.BinOp := .sub .wrapping) : Statement :=
  match ((cfeBody.blocks[4]?).bind (·.statements[3]?)).getD ⟨0, .end 0⟩ with
  | ⟨id, .define v (.binary _ x y)⟩ => ⟨id, .define v (.binary op x y)⟩
  | st => st

/-- U's binary instruction (by default the one U has: `v12 = sub v2 v0`). -/
def cfeBin (op : Fe.Sonatina.BinOp := .sub) : HStmt := ⟨[(12, .int 256)], .base (.bin op (.var 2) (.var 0))⟩

/-- The checker's state at the subtraction: its operands defined, of the classes `c` and `c'`, their U values bound. -/
def atSub (c : Class := .word 256 false) (c' : Class := c) : Abs := ⟨[(7, c), (8, c')], [2, 0], {}, [], 0, []⟩

/-- The statement `st` from the state `a`, against `i`, through the dispatcher. -/
def cfeSubOk (a : Abs := atSub) (st : Statement := cfeSub) (i : HStmt := cfeBin) : Option Abs :=
  stmtOk P [] cfeBody cfeRec a st [i]

/-- The subtraction: defined, a `u256`, its U value bound. -/
theorem accept_sub :
    cfeSubOk = some ⟨[(9, .word 256 false), (7, .word 256 false), (8, .word 256 false)], [12, 2, 0], {}, [], 0, []⟩ := by
  decide +kernel

/-- An operand of another class than its type's (a `u128`'s; both signed): refused. -/
theorem reject_arithClass :
    cfeSubOk (a := atSub (.word 256 false) (.word 128 false)) = none ∧ cfeSubOk (a := atSub (.word 256 true)) = none := by
  decide +kernel

/-- U adds where N subtracts: refused. -/
theorem reject_subAdd : cfeSubOk (i := cfeBin .add) = none := by
  decide +kernel

/-- N's subtraction checked: refused (its overflow reverts; U's `sub` wraps). -/
theorem reject_checkedSub : cfeSubOk (st := cfeSub (.sub .checked)) = none := by
  decide +kernel

/-! ## C10: casts -/

/-- `impl_trait_u64__from_word`'s plan: `define 1 = call __bitcast<u256, u64>(0)` in `v2 = trunc v0 i64`. -/
def u64Rec : FnRec := records.impl_trait_u64__from_word

/-- Its body. -/
def u64Body : Body := Reader.bodyOf P (u64Rec.func?.getD 0)

/-- U's cast of `v0` to `bits` bits in `v2` (by default the one U has). -/
def u64Cast (op : Fe.Sonatina.CastOp := .trunc) (bits : Nat := 64) : HStmt :=
  ⟨[(2, .int bits)], .base (.cast op (.var 0) (.int bits))⟩

/-- The `bitcast` from the word defined, against `seg`, with the plan `r`, through the dispatcher. -/
def u64Ok (seg : List HStmt := [u64Cast]) (r : FnRec := u64Rec) : Option Abs :=
  stmtOk P [] u64Body r ⟨[(0, .word 256 false)], [0], {}, [], 0, []⟩ (Reader.stmtAt u64Body 0) seg

theorem accept_truncPlan : checkFns P irU.module [u64Rec] = true := by
  decide +kernel

theorem u64FromWord_sim : FuncSim P irU.module u64Rec :=
  checkFn_sound accept_truncPlan List.mem_cons_self

/-- `bitcast` and `scalarCast` of the same width, carried by nothing. -/
theorem accept_cast0Plans :
    checkFns P irU.module [records.impl_trait_usize__from_word] = true ∧
      checkFns P irU.module [records.impl_trait_usize__to_word] = true := by
  decide +kernel

/-- The truncation: defined, a `u64`, its U value bound. -/
theorem accept_trunc : u64Ok = some ⟨[(1, .word 64 false), (0, .word 256 false)], [2, 0], {}, [], 0, []⟩ := by
  decide +kernel

/-- `sext` of the unsigned word: refused. -/
theorem reject_sextUnsigned : u64Ok [u64Cast .sext] = none := by
  decide +kernel

/-- No instruction, the plan holding the `u64` where it holds the `u256`: refused, the widths differ. -/
theorem reject_cast0Width :
    u64Ok [] { u64Rec with values := u64Rec.values.map fun (v, src) => if v = 1 then (v, .value 0) else (v, src) } =
      none := by
  decide +kernel

/-- `<u64 as IntWord>::to_word`'s body, the type of its value `1` (the cast's source) `src`. -/
def toWordBody (src : TypeId := lib.ty.«u64».id) : Body :=
  let b := lib.fn.«<u64 as core::num::IntWord>::to_word».body
  { b with values := b.values.modify 1 fun info => { info with ty := src } }

/-- A hand plan: `1` held in `v3`, `2` in `v5`. -/
def toWordRec : FnRec := { (default : FnRec) with values := [(1, .value 3), (2, .value 5)] }

/-- Statement 1, `define 2 = scalarCast 1 u256`, `1` of the class `c`, against U's `v5 = op v3 i256`. -/
def toWordOk (op : Fe.Sonatina.CastOp) (src : TypeId := lib.ty.«u64».id) (c : Class := .word 64 false) :
    Option Abs :=
  stmtOk P [] (toWordBody src) toWordRec ⟨[(1, c)], [3], {}, [], 0, []⟩ (Reader.stmtAt (toWordBody src) 1)
    [⟨[(5, .int 256)], .base (.cast op (.var 3) (.int 256))⟩]

/-- `zext` of the `u64`; `sext` of an `i256`: defined, a `u256`, the U value bound. -/
theorem accept_ext :
    toWordOk .zext = some ⟨[(2, .word 256 false), (1, .word 64 false)], [5, 3], {}, [], 0, []⟩ ∧
      toWordOk .sext lib.ty.«i256».id (.word 256 true) =
        some ⟨[(2, .word 256 false), (1, .word 256 true)], [5, 3], {}, [], 0, []⟩ := by
  decide +kernel

/-- `zext` of the signed `i256`: refused. -/
theorem reject_zextSigned : toWordOk .zext lib.ty.«i256».id (.word 256 true) = none := by
  decide +kernel

/-- `trunc` of the `u64` to 256 bits, a widening: refused. -/
theorem reject_truncWidening : toWordOk .trunc = none := by
  decide +kernel

/-! ## C2: builtins that read the call -/

/-- `<CallData as ByteSource>::word_at`'s body. -/
def wordAtBody : Body := lib.fn.«<std::evm::calldata::CallData as core::abi::ByteSource>::word_at».body

/-- A hand plan: `4` held in `v6`, `5` in `v7`; and `size`'s `2` in `v1`. -/
def envRec : FnRec := { (default : FnRec) with values := [(4, .value 6), (5, .value 7), (2, .value 1)] }

/-- Statement 3, `define 5 = call calldataload(4)`, `4` a `u256`, against `i` (by default `v7 = evm_calldata_load v6`). -/
def loadOk (i : HStmt := ⟨[(7, .int 256)], .base (.evm .calldataLoad [.var 6])⟩) : Option Abs :=
  stmtOk P [] wordAtBody envRec ⟨[(4, .word 256 false)], [6], {}, [], 0, []⟩ (Reader.stmtAt wordAtBody 3) [i]

/-- `<CallData as ByteSource>::size`'s statement 0, `define 2 = call calldatasize()`, against `i` (by default
    `v1 = evm_calldata_size`). -/
def sizeOk (i : HStmt := ⟨[(1, .int 256)], .base (.evm .calldataSize [])⟩) : Option Abs :=
  let b := lib.fn.«<std::evm::calldata::CallData as core::abi::ByteSource>::size».body
  stmtOk P [] b envRec ⟨[], [], {}, [], 0, []⟩ (Reader.stmtAt b 0) [i]

/-- Both builtins: defined, a `u256`, the U value bound. -/
theorem accept_env :
    loadOk = some ⟨[(5, .word 256 false), (4, .word 256 false)], [7, 6], {}, [], 0, []⟩ ∧
      sizeOk = some ⟨[(2, .word 256 false)], [1], {}, [], 0, []⟩ := by
  decide +kernel

/-- `calldataload` of another operand than N's offset (a U value, an immediate): refused. -/
theorem reject_loadOther :
    loadOk ⟨[(7, .int 256)], .base (.evm .calldataLoad [.var 3])⟩ = none ∧
      loadOk ⟨[(7, .int 256)], .base (.evm .calldataLoad [.imm 256 0])⟩ = none := by
  decide +kernel

/-- `calldatasize` carried by a `calldataload`: refused. -/
theorem reject_sizeAsLoad : sizeOk ⟨[(1, .int 256)], .base (.evm .calldataLoad [.imm 256 0])⟩ = none := by
  decide +kernel

/-! ## Shifts, unary ops, numeric `comp` intrinsic, and EVM builtins -/

private def tyInfo (name : String) (kind : TyKind) : TypeInfo :=
  { (default : TypeInfo) with name, kind }

/-- Synthetic program with `u256` (0), `i256` (1), `bool` (2), `()` (3), `view u256` (4), and intrinsics for
    the newly supported EVM builtins and numeric `lt`. -/
def synP : Program :=
  let types : Array TypeInfo := #[
    tyInfo "u256" (.int 256 false),
    tyInfo "i256" (.int 256 true),
    tyInfo "bool" .bool,
    tyInfo "()" (.tuple #[]),
    tyInfo "view u256" (.capability .view 0)
  ]
  let mkBuiltin (n : Builtin) (ps : Array TypeId) (res : TypeId) : Fe.IR.Func :=
    { name := reprStr n, mayReturn := true, kind := .intrinsic (.builtin n) ps res #[] }
  let funcs : Array Fe.IR.Func := #[
    mkBuiltin .Address #[] 0,
    mkBuiltin .Caller #[] 0,
    mkBuiltin .CallValue #[] 0,
    mkBuiltin .Origin #[] 0,
    mkBuiltin .GasPrice #[] 0,
    mkBuiltin .CoinBase #[] 0,
    mkBuiltin .Timestamp #[] 0,
    mkBuiltin .Number #[] 0,
    mkBuiltin .PrevRandao #[] 0,
    mkBuiltin .GasLimit #[] 0,
    mkBuiltin .ChainId #[] 0,
    mkBuiltin .BaseFee #[] 0,
    mkBuiltin .BlobBaseFee #[] 0,
    mkBuiltin .SelfBalance #[] 0,
    mkBuiltin .Gas #[] 0,
    mkBuiltin .CallDataSize #[] 0,
    mkBuiltin .CodeSize #[] 0,
    mkBuiltin .ReturnDataSize #[] 0,
    mkBuiltin .CallDataLoad #[4] 0,
    mkBuiltin .Sload #[4] 0,
    mkBuiltin .Balance #[4] 0,
    mkBuiltin .BlockHash #[4] 0,
    mkBuiltin .BlobHash #[4] 0,
    mkBuiltin .ExtCodeSize #[4] 0,
    mkBuiltin .ExtCodeHash #[4] 0,
    mkBuiltin .AddMod #[4, 4, 4] 0,
    mkBuiltin .MulMod #[4, 4, 4] 0,
    mkBuiltin .Sstore #[4, 4] 3,
    { name := "__lt_u256", mayReturn := true, kind := .intrinsic (.numeric (.binary (.comp .lt))) #[4, 4] 2 #[] }
  ]
  { (default : Program) with types, funcs }

private def synVal (ty : TypeId) : ValueInfo :=
  { (default : ValueInfo) with ty }

/-- Body with values `[0 : u256, 1 : u256, 2 : i256, 3 : bool, 4 : u256/i256/bool/()]`. -/
def synBody (resTy : TypeId := 0) : Body :=
  { (default : Body) with values := #[synVal 0, synVal 0, synVal 1, synVal 2, synVal resTy] }

def synRec : FnRec :=
  { (default : FnRec) with
    values := [(0, .value 10), (1, .value 11), (2, .value 12), (3, .value 13), (4, .value 14)] }

def synAbs : Abs :=
  ⟨[(0, .word 256 false), (1, .word 256 false), (2, .word 256 true), (3, .word 1 false)], [10, 11, 12, 13], {}, [], 0, []⟩

def synOp (v : Nat) : Fe.IR.Operand := ⟨v, .copy⟩

def synOk (resTy : TypeId) (kind : StatementKind) (i : HStmt) (r : FnRec := synRec) : Option Abs :=
  stmtOk synP [] (synBody resTy) r synAbs ⟨0, kind⟩ [i]

/-- Shifts (`shl`, unsigned `shr`, signed `sar` with reversed U operand order) are accepted. -/
theorem accept_shifts :
    synOk 0 (.define 4 (.binary .shl (synOp 0) (synOp 1)))
        ⟨[(14, .int 256)], .base (.bin .shl (.var 11) (.var 10))⟩ =
      some ⟨(4, .word 256 false) :: synAbs.dN, 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk 0 (.define 4 (.binary .shr (synOp 0) (synOp 1)))
        ⟨[(14, .int 256)], .base (.bin .shr (.var 11) (.var 10))⟩ =
      some ⟨(4, .word 256 false) :: synAbs.dN, 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk 1 (.define 4 (.binary .shr (synOp 2) (synOp 2)))
        ⟨[(14, .int 256)], .base (.bin .sar (.var 12) (.var 12))⟩ =
      some ⟨(4, .word 256 true) :: synAbs.dN, 14 :: synAbs.dU, {}, [], 0, []⟩ := by
  decide +kernel

/-- Unswapped shift operands and signed/unsigned `shr`/`sar` mismatches are refused. -/
theorem reject_shifts :
    synOk 0 (.define 4 (.binary .shl (synOp 0) (synOp 1)))
        ⟨[(14, .int 256)], .base (.bin .shl (.var 10) (.var 11))⟩ = none ∧
    synOk 0 (.define 4 (.binary .shr (synOp 0) (synOp 1)))
        ⟨[(14, .int 256)], .base (.bin .shr (.var 10) (.var 11))⟩ = none ∧
    synOk 0 (.define 4 (.binary .shr (synOp 0) (synOp 1)))
        ⟨[(14, .int 256)], .base (.bin .sar (.var 11) (.var 10))⟩ = none ∧
    synOk 1 (.define 4 (.binary .shr (synOp 2) (synOp 2)))
        ⟨[(14, .int 256)], .base (.bin .shr (.var 12) (.var 12))⟩ = none := by
  decide +kernel

/-- Unary `not`, `bitNot`, and wrapping `neg` (both `neg` and `sub 0`) are accepted. -/
theorem accept_unary :
    synOk 2 (.define 4 (.unary .not (synOp 3)))
        ⟨[(14, .int 1)], .base (.isZero (.var 13))⟩ =
      some ⟨(4, .word 1 false) :: synAbs.dN, 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk 0 (.define 4 (.unary .bitNot (synOp 0)))
        ⟨[(14, .int 256)], .base (.not (.var 10))⟩ =
      some ⟨(4, .word 256 false) :: synAbs.dN, 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk 1 (.define 4 (.unary (.neg .wrapping) (synOp 2)))
        ⟨[(14, .int 256)], .base (.neg (.var 12))⟩ =
      some ⟨(4, .word 256 true) :: synAbs.dN, 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk 1 (.define 4 (.unary (.neg .wrapping) (synOp 2)))
        ⟨[(14, .int 256)], .base (.bin .sub (.imm 256 0) (.var 12))⟩ =
      some ⟨(4, .word 256 true) :: synAbs.dN, 14 :: synAbs.dU, {}, [], 0, []⟩ := by
  decide +kernel

/-- Checked `neg`, non-zero `sub` for `neg`, and type/instruction mismatches for `not`/`bitNot` are refused. -/
theorem reject_unary :
    synOk 1 (.define 4 (.unary (.neg .checked) (synOp 2)))
        ⟨[(14, .int 256)], .base (.neg (.var 12))⟩ = none ∧
    synOk 1 (.define 4 (.unary (.neg .wrapping) (synOp 2)))
        ⟨[(14, .int 256)], .base (.bin .sub (.imm 256 1) (.var 12))⟩ = none ∧
    synOk 2 (.define 4 (.unary .not (synOp 3)))
        ⟨[(14, .int 1)], .base (.not (.var 13))⟩ = none ∧
    synOk 0 (.define 4 (.unary .bitNot (synOp 0)))
        ⟨[(14, .int 1)], .base (.isZero (.var 10))⟩ = none ∧
    synOk 2 (.define 4 (.unary .bitNot (synOp 3)))
        ⟨[(14, .int 1)], .base (.not (.var 13))⟩ = none := by
  decide +kernel

/-- Numeric comparison intrinsic (`__lt_u256`): accepted when `cmp` matches, refused otherwise. -/
theorem accept_reject_numCmp :
    synOk 2 (.define 4 (.call "" 28 #[synOp 0, synOp 1] #[]))
        ⟨[(14, .int 1)], .base (.cmp .lt (.var 10) (.var 11))⟩ =
      some ⟨(4, .word 1 false) :: synAbs.dN, 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk 2 (.define 4 (.call "" 28 #[synOp 0, synOp 1] #[]))
        ⟨[(14, .int 1)], .base (.cmp .gt (.var 10) (.var 11))⟩ = none := by
  decide +kernel

private def ctxPairs : List (Nat × Fe.Sonatina.EvmOp) :=
  [(0, .address), (1, .caller), (2, .callValue), (3, .origin), (4, .gasPrice), (5, .coinbase),
   (6, .timestamp), (7, .number), (8, .prevRandao), (9, .gasLimit), (10, .chainId), (11, .baseFee),
   (12, .blobBaseFee), (13, .selfBalance), (14, .gas), (15, .calldataSize), (16, .codeSize),
   (17, .returnDataSize)]

private def word1Pairs : List (Nat × Fe.Sonatina.EvmOp) :=
  [(18, .calldataLoad), (19, .sload), (20, .balance), (21, .blockHash), (22, .blobHash),
   (23, .extCodeSize), (24, .extCodeHash)]

/-- All newly added EVM context, 1-arg, 3-arg, and `Sstore` builtins are accepted. -/
theorem accept_evmBuiltins :
    ctxPairs.all (fun (fid, eop) =>
      synOk 0 (.define 4 (.call "" fid #[] #[])) ⟨[(14, .int 256)], .base (.evm eop [])⟩ ==
        some ⟨(4, .word 256 false) :: synAbs.dN, 14 :: synAbs.dU, {}, [], 0, []⟩) = true ∧
    word1Pairs.all (fun (fid, eop) =>
      synOk 0 (.define 4 (.call "" fid #[synOp 0] #[])) ⟨[(14, .int 256)], .base (.evm eop [.var 10])⟩ ==
        some ⟨(4, .word 256 false) :: synAbs.dN, 14 :: synAbs.dU, {}, [], 0, []⟩) = true ∧
    synOk 0 (.define 4 (.call "" 25 #[synOp 0, synOp 1, synOp 0] #[]))
        ⟨[(14, .int 256)], .base (.evm .addMod [.var 10, .var 11, .var 10])⟩ =
      some ⟨(4, .word 256 false) :: synAbs.dN, 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk 0 (.define 4 (.call "" 26 #[synOp 0, synOp 1, synOp 0] #[]))
        ⟨[(14, .int 256)], .base (.evm .mulMod [.var 10, .var 11, .var 10])⟩ =
      some ⟨(4, .word 256 false) :: synAbs.dN, 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk 3 (.define 4 (.call "" 27 #[synOp 0, synOp 1] #[]))
        ⟨[], .base (.evm .sstore [.var 10, .var 11])⟩
        { synRec with values := [(0, .value 10), (1, .value 11), (2, .value 12), (3, .value 13)] } =
      some ⟨(4, .erased) :: synAbs.dN, synAbs.dU, {}, [], 0, []⟩ := by
  decide +kernel

/-- Mismatched EVM ops, wrong `Sstore` dst/class, wrong arg count/class, and non-empty effects are refused. -/
theorem reject_evmBuiltins :
    synOk 0 (.define 4 (.call "" 0 #[] #[])) ⟨[(14, .int 256)], .base (.evm .caller [])⟩ = none ∧
    synOk 0 (.define 4 (.call "" 19 #[synOp 0] #[])) ⟨[(14, .int 256)], .base (.evm .balance [.var 10])⟩ = none ∧
    synOk 0 (.define 4 (.call "" 19 #[synOp 3] #[])) ⟨[(14, .int 256)], .base (.evm .sload [.var 13])⟩ = none ∧
    synOk 0 (.define 4 (.call "" 25 #[synOp 0, synOp 1, synOp 0] #[]))
        ⟨[(14, .int 256)], .base (.evm .mulMod [.var 10, .var 11, .var 10])⟩ = none ∧
    synOk 3 (.define 4 (.call "" 27 #[synOp 0, synOp 1] #[]))
        ⟨[(14, .int 256)], .base (.evm .sstore [.var 10, .var 11])⟩ = none ∧
    synOk 3 (.define 4 (.call "" 27 #[synOp 0, synOp 1] #[]))
        ⟨[], .base (.evm .sstore [.var 10, .var 11])⟩ = none ∧
    synOk 0 (.define 4 (.call "" 27 #[synOp 0, synOp 1] #[]))
        ⟨[], .base (.evm .sstore [.var 10, .var 11])⟩
        { synRec with values := [(0, .value 10), (1, .value 11), (2, .value 12), (3, .value 13)] } = none ∧
    synOk 0 (.define 4 (.call "" 14 #[] #[default])) ⟨[(14, .int 256)], .base (.evm .gas [])⟩ = none := by
  decide +kernel


def synRec2 : FnRec :=
  { synRec with values := [(0, .value 10), (1, .value 11), (2, .value 12), (3, .value 13), (4, .value 15)] }

def synOk2 (resTy : TypeId) (kind : StatementKind) (i1 i2 : HStmt) (r : FnRec := synRec2) : Option Abs :=
  stmtOk synP [] (synBody resTy) r synAbs ⟨0, kind⟩ [i1, i2]

/-- 2-instruction negated comparisons (`notEq`, `gtEq`, `ltEq`, `lt`, `gt`, plus numeric intrinsic) are accepted. -/
theorem accept_cmp2 :
    synOk2 2 (.define 4 (.binary (.comp .notEq) (synOp 0) (synOp 1)))
        ⟨[(14, .int 1)], .base (.cmp .eq (.var 10) (.var 11))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ =
      some ⟨(4, .word 1 false) :: synAbs.dN, 15 :: 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk2 2 (.define 4 (.binary (.comp .notEq) (synOp 3) (synOp 3)))
        ⟨[(14, .int 1)], .base (.cmp .eq (.var 13) (.var 13))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ =
      some ⟨(4, .word 1 false) :: synAbs.dN, 15 :: 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk2 2 (.define 4 (.binary (.comp .gtEq) (synOp 0) (synOp 1)))
        ⟨[(14, .int 1)], .base (.cmp .lt (.var 10) (.var 11))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ =
      some ⟨(4, .word 1 false) :: synAbs.dN, 15 :: 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk2 2 (.define 4 (.binary (.comp .gtEq) (synOp 2) (synOp 2)))
        ⟨[(14, .int 1)], .base (.cmp .slt (.var 12) (.var 12))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ =
      some ⟨(4, .word 1 false) :: synAbs.dN, 15 :: 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk2 2 (.define 4 (.binary (.comp .ltEq) (synOp 0) (synOp 1)))
        ⟨[(14, .int 1)], .base (.cmp .gt (.var 10) (.var 11))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ =
      some ⟨(4, .word 1 false) :: synAbs.dN, 15 :: 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk2 2 (.define 4 (.binary (.comp .ltEq) (synOp 2) (synOp 2)))
        ⟨[(14, .int 1)], .base (.cmp .sgt (.var 12) (.var 12))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ =
      some ⟨(4, .word 1 false) :: synAbs.dN, 15 :: 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk2 2 (.define 4 (.binary (.comp .lt) (synOp 0) (synOp 1)))
        ⟨[(14, .int 1)], .base (.cmp .ge (.var 10) (.var 11))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ =
      some ⟨(4, .word 1 false) :: synAbs.dN, 15 :: 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk2 2 (.define 4 (.binary (.comp .gt) (synOp 2) (synOp 2)))
        ⟨[(14, .int 1)], .base (.cmp .sle (.var 12) (.var 12))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ =
      some ⟨(4, .word 1 false) :: synAbs.dN, 15 :: 14 :: synAbs.dU, {}, [], 0, []⟩ ∧
    synOk2 2 (.define 4 (.call "" 28 #[synOp 0, synOp 1] #[]))
        ⟨[(14, .int 1)], .base (.cmp .ge (.var 10) (.var 11))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ =
      some ⟨(4, .word 1 false) :: synAbs.dN, 15 :: 14 :: synAbs.dU, {}, [], 0, []⟩ := by
  decide +kernel

/-- Mismatched `cmp2` pairing, clobbered `z1`/`z2`, wrong `isZero` arg, wrong `r.val`, or `bool` order: refused. -/
theorem reject_cmp2 :
    synOk2 2 (.define 4 (.binary (.comp .notEq) (synOp 0) (synOp 1)))
        ⟨[(14, .int 1)], .base (.cmp .eq (.var 10) (.var 11))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 99))⟩ = none ∧
    synOk2 2 (.define 4 (.binary (.comp .notEq) (synOp 0) (synOp 1)))
        ⟨[(10, .int 1)], .base (.cmp .eq (.var 10) (.var 11))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 10))⟩ = none ∧
    synOk2 2 (.define 4 (.binary (.comp .notEq) (synOp 0) (synOp 1)))
        ⟨[(14, .int 1)], .base (.cmp .eq (.var 10) (.var 11))⟩
        ⟨[(14, .int 1)], .base (.isZero (.var 14))⟩ = none ∧
    synOk2 2 (.define 4 (.binary (.comp .notEq) (synOp 0) (synOp 1)))
        ⟨[(14, .int 1)], .base (.cmp .eq (.var 10) (.var 11))⟩
        ⟨[(11, .int 1)], .base (.isZero (.var 14))⟩ synRec = none ∧
    synOk2 2 (.define 4 (.binary (.comp .notEq) (synOp 0) (synOp 1)))
        ⟨[(14, .int 1)], .base (.cmp .ne (.var 10) (.var 11))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ = none ∧
    synOk2 2 (.define 4 (.binary (.comp .gtEq) (synOp 0) (synOp 1)))
        ⟨[(14, .int 1)], .base (.cmp .slt (.var 10) (.var 11))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ = none ∧
    synOk2 2 (.define 4 (.binary (.comp .gtEq) (synOp 2) (synOp 2)))
        ⟨[(14, .int 1)], .base (.cmp .lt (.var 12) (.var 12))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ = none ∧
    synOk2 2 (.define 4 (.binary (.comp .lt) (synOp 3) (synOp 3)))
        ⟨[(14, .int 1)], .base (.cmp .ge (.var 13) (.var 13))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ = none ∧
    synOk2 2 (.define 4 (.binary (.comp .notEq) (synOp 0) (synOp 1)))
        ⟨[(14, .int 1)], .base (.cmp .eq (.var 10) (.var 11))⟩
        ⟨[(15, .int 1)], .base (.not (.var 14))⟩ = none ∧
    synOk2 2 (.define 4 (.binary (.comp .notEq) (synOp 0) (synOp 1)))
        ⟨[(14, .int 1)], .base (.cmp .eq (.var 10) (.var 11))⟩
        ⟨[(15, .int 1)], .base (.isZero (.var 14))⟩ synRec = none := by
  decide +kernel

private def cmp2Body : Body :=
  { (default : Body) with
    paramCount := 2,
    inputs := #[⟨.param 0 .memory false, .value 0⟩, ⟨.param 1 .memory false, .value 1⟩],
    values := #[synVal 0, synVal 0, synVal 2],
    blocks := #[⟨#[], #[⟨0, .define 2 (.binary (.comp .notEq) (synOp 0) (synOp 1))⟩],
      .«return» (some ⟨2, .copy⟩)⟩] }

private def cmp2Prog : Program :=
  { synP with
    funcs := #[{ name := "cmp2_neq", mayReturn := true, kind := .body .func false false 2 cmp2Body }] }

private def cmp2Func : HFunc :=
  { name := "cmp2_neq", params := [(0, .int 256), (1, .int 256)], rets := [.int 1],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [⟨[(10, .int 1)], .base (.cmp .eq (.var 0) (.var 1))⟩,
               ⟨[(11, .int 1)], .base (.isZero (.var 10))⟩], .base (.ret [.var 11])⟩
    ] }

private def cmp2Rec : FnRec :=
  { symbol := "cmp2_neq", origin := .body 0 [.word 256 false, .word 256 false] false,
    params := [⟨.param 0, .word 256 false⟩, ⟨.param 1, .word 256 false⟩],
    ret := .word 1 false, prologue := [], blocks := [(0, [1])], helpers := [],
    values := [(0, .value 0), (1, .value 1), (2, .value 11)], roots := [],
    stmts := [(0, [⟨1, 0, 2⟩])], phis := [], paramStores := [], edges := [], sides := [], terms := [] }

private def cmp2Mod : HModule :=
  { (default : HModule) with funcs := [cmp2Func] }

theorem accept_cmp2_fn : checkFns cmp2Prog cmp2Mod [cmp2Rec] = true := by
  decide +kernel

theorem cmp2_fn_sim : FuncSim cmp2Prog cmp2Mod cmp2Rec :=
  checkFn_sound accept_cmp2_fn List.mem_cons_self

/-! ## Value projections (`projectValue` against `extract_value`) -/

private def projFields : Fields := .cons (.word 256 false) (.cons (.word 1 false) .nil)

private def projP : Program :=
  let types : Array TypeInfo := #[
    tyInfo "u256" (.int 256 false),
    tyInfo "bool" .bool,
    tyInfo "(u256, bool)" (.tuple #[0, 1])
  ]
  { (default : Program) with types }

private def projBody : Body :=
  { (default : Body) with
    paramCount := 1,
    inputs := #[⟨.param 0 .memory false, .value 0⟩],
    values := #[synVal 2, synVal 0, synVal 1],
    blocks := #[⟨#[], #[
      ⟨0, .define 1 (.projectValue (synOp 0) #[.field 0])⟩,
      ⟨1, .define 2 (.projectValue (synOp 0) #[.field 1])⟩
    ], .«return» (some (synOp 1))⟩] }

private def projProg : Program :=
  { projP with
    funcs := #[{ name := "proj_pair", mayReturn := true, kind := .body .func false false 0 projBody }] }

private def projRec : FnRec :=
  { symbol := "proj_pair", origin := .body 0 [.agg projFields] false,
    params := [⟨.param 0, .agg projFields⟩],
    ret := .word 256 false, prologue := [], blocks := [(0, [1])], helpers := [],
    values := [(0, .value 10), (1, .value 11), (2, .value 12)], roots := [],
    stmts := [(0, [⟨1, 0, 1⟩]), (1, [⟨1, 1, 2⟩])], phis := [], paramStores := [], edges := [], sides := [],
    terms := [] }

private def projFunc : HFunc :=
  { name := "proj_pair", params := [(10, .struct "layout_pair")], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [⟨[(11, .int 256)], .extractConst (.var 10) 0⟩,
               ⟨[(12, .int 1)], .extractConst (.var 10) 1⟩], .base (.ret [.var 11])⟩
    ] }

private def projMod : HModule :=
  { (default : HModule) with funcs := [projFunc] }

private def projAbs : Abs := ⟨[(0, .agg projFields)], [10], {}, [], 0, []⟩

private def projStmtOk (path : Path) (seg : List HStmt) (a : Abs := projAbs) (r : FnRec := projRec)
    (v : ValueId := 1) : Option Abs :=
  stmtOk projP [] projBody r a ⟨0, .define v (.projectValue (synOp 0) path)⟩ seg

/-- `projectValue` along `#[.field 0]` and `#[.field 1]` against `extract_value`: accepted with field classes, and
    the full two-projection body passes `checkFns` and yields `FuncSim`. -/
theorem accept_proj :
    projStmtOk #[.field 0] [⟨[(11, .int 256)], .extractConst (.var 10) 0⟩] =
      some ⟨(1, .word 256 false) :: projAbs.dN, 11 :: projAbs.dU, {}, [], 0, []⟩ ∧
    projStmtOk #[.field 1] [⟨[(12, .int 1)], .extractConst (.var 10) 1⟩] (v := 2) =
      some ⟨(2, .word 1 false) :: projAbs.dN, 12 :: projAbs.dU, {}, [], 0, []⟩ ∧
    checkFns projProg projMod [projRec] = true := by
  decide +kernel

theorem proj_fn_sim : FuncSim projProg projMod projRec :=
  checkFn_sound (by decide +kernel : checkFns projProg projMod [projRec] = true) List.mem_cons_self

/-- Mismatched field index, out-of-bounds field, wrong base operand, non-aggregate class, clobbered dst, wrong `r.val`,
    multi-step or non-field path, wrong instruction, and 0/2-instruction segments are refused. -/
theorem reject_proj :
    projStmtOk #[.field 1] [⟨[(11, .int 256)], .extractConst (.var 10) 0⟩] = none ∧
    projStmtOk #[.field 2] [⟨[(11, .int 256)], .extractConst (.var 10) 2⟩] = none ∧
    projStmtOk #[.field 0] [⟨[(11, .int 256)], .extractConst (.var 99) 0⟩] = none ∧
    projStmtOk #[.field 0] [⟨[(11, .int 256)], .extractConst (.var 10) 0⟩]
      (a := ⟨[(0, .word 256 false)], [10], {}, [], 0, []⟩) = none ∧
    projStmtOk #[.field 0] [⟨[(10, .int 256)], .extractConst (.var 10) 0⟩]
      (r := { projRec with values := [(0, .value 10), (1, .value 10)] }) = none ∧
    projStmtOk #[.field 0] [⟨[(13, .int 256)], .extractConst (.var 10) 0⟩] = none ∧
    projStmtOk #[.field 0, .field 0] [⟨[(11, .int 256)], .extractConst (.var 10) 0⟩] = none ∧
    projStmtOk #[.index (.const 0)] [⟨[(11, .int 256)], .extractConst (.var 10) 0⟩] = none ∧
    projStmtOk #[.field 0] [⟨[(11, .int 256)], .base (.neg (.var 10))⟩] = none ∧
    projStmtOk #[.field 0] [] = none ∧
    projStmtOk #[.field 0]
      [⟨[(11, .int 256)], .extractConst (.var 10) 0⟩, ⟨[(12, .int 1)], .extractConst (.var 10) 1⟩] = none := by
  decide +kernel

/-! ## Milestone 2: `evm_code_load` (`codeLoad1Ok`) and object-held cells (`Class.obj`) -/

private def m2CodeArgsCls : Class := .agg (.cons (.word 256 false) .nil)

private def m2P : Program :=
  let types : Array TypeInfo := #[
    { tyInfo "u256" (.int 256 false) with memory := some { size := 32, offsets := none } },
    tyInfo "CodeArgs" (.struct #[⟨"offset", 0⟩]),
    tyInfo "&CodeArgs" (.capability .view 1),
    tyInfo "CodePtr<u256>" (.ptr 0 .code),
    tyInfo "&u256" (.capability .view 0)
  ]
  { (default : Program) with types }

private def m2Body : Body :=
  { (default : Body) with
    paramCount := 2,
    inputs := #[⟨.param 0 .memory false, .value 0⟩, ⟨.param 1 .memory false, .value 1⟩],
    values := #[synVal 2, synVal 0, synVal 0, synVal 0, synVal 3, synVal 0, synVal 4],
    blocks := #[⟨#[], #[
      ⟨0, .define 2 (.load ⟨.capabilityTarget 0, #[.field 0], 0⟩ .copy)⟩,
      ⟨1, .define 3 (.binary (.add .wrapping) (synOp 2) (synOp 1))⟩,
      ⟨2, .define 4 (.pointerCast (synOp 3) 3)⟩,
      ⟨3, .define 5 (.load ⟨.deref 4, #[], 0⟩ .copy)⟩
    ], .«return» (some (synOp 5))⟩] }

private def m2Prog : Program :=
  { m2P with
    funcs := #[{ name := "CodeArgs::word_at", mayReturn := true, kind := .body .func false false 0 m2Body }] }

private def m2Rec : FnRec :=
  { symbol := "CodeArgs_word_at", origin := .body 0 [.obj m2CodeArgsCls, .word 256 false] false,
    params := [⟨.param 0, .obj m2CodeArgsCls⟩, ⟨.param 1, .word 256 false⟩],
    ret := .word 256 false, prologue := [], blocks := [(0, [1])], helpers := [],
    values := [(0, .value 10), (1, .value 11), (2, .value 13), (3, .value 14), (4, .value 14), (5, .value 15),
      (6, .value 12)],
    roots := [],
    stmts := [(0, [⟨1, 0, 2⟩]), (1, [⟨1, 2, 3⟩]), (2, [⟨1, 3, 3⟩]), (3, [⟨1, 3, 4⟩])],
    phis := [], paramStores := [], edges := [], sides := [], terms := [] }

private def m2Structs : List (String × List Fe.Sonatina.Ty) := [("layout_ca", [.int 256])]

private def m2Func : HFunc :=
  { name := "CodeArgs_word_at", params := [(10, .objRef (.struct "layout_ca")), (11, .int 256)], rets := [.int 256],
    blocks := [
      ⟨0, [], [], .base (.jump 1)⟩,
      ⟨1, [], [
        ⟨[(12, .objRef (.int 256))], .objProj (.struct "layout_ca") (.var 10) [.imm 256 0]⟩,
        ⟨[(13, .int 256)], .objLoad (.int 256) (.var 12)⟩,
        ⟨[(14, .int 256)], .base (.bin .add (.var 13) (.var 11))⟩,
        ⟨[(15, .int 256)], .base (.evm .codeLoad [.var 14])⟩
      ], .base (.ret [.var 15])⟩
    ] }

private def m2Mod : HModule :=
  { (default : HModule) with structs := m2Structs, funcs := [m2Func] }

private def m2Abs0 : Abs := ⟨[(0, .obj m2CodeArgsCls), (1, .word 256 false)], [10, 11], {}, [], 0, []⟩
private def m2AbsPtr : Abs := ⟨[(3, .word 256 false), (4, .statePtr .code)], [10, 11, 12, 13, 14], {}, [], 0, []⟩
private def m2AbsScalarObj : Abs := ⟨[(6, .obj (.word 256 false))], [12], {}, [], 0, []⟩

/-- `objLoad2Ok`, `ptrCast0Ok`, `codeLoad1Ok`, `objProj1Ok`, `objLoad1Ok`, `objRef0Ok`, and full `CodeArgs::word_at`
    `FuncSim`. -/
theorem accept_m2_obj_and_codeload :
    stmtOk m2Prog [] m2Body m2Rec m2Abs0
      ⟨0, .define 2 (.load ⟨.capabilityTarget 0, #[.field 0], 0⟩ .copy)⟩
      [⟨[(12, .objRef (.int 256))], .objProj (.struct "layout_ca") (.var 10) [.imm 256 0]⟩,
       ⟨[(13, .int 256)], .objLoad (.int 256) (.var 12)⟩] m2Structs =
      some ⟨(2, .word 256 false) :: m2Abs0.dN, 13 :: 12 :: m2Abs0.dU, {}, [], 0, []⟩ ∧
    stmtOk m2Prog [] m2Body m2Rec m2AbsPtr
      ⟨2, .define 4 (.pointerCast (synOp 3) 3)⟩ [] m2Structs =
      some ⟨(4, .statePtr .code) :: m2AbsPtr.dN, m2AbsPtr.dU, {}, [], 0, []⟩ ∧
    stmtOk m2Prog [] m2Body m2Rec m2AbsPtr
      ⟨3, .define 5 (.load ⟨.deref 4, #[], 0⟩ .copy)⟩
      [⟨[(15, .int 256)], .base (.evm .codeLoad [.var 14])⟩] m2Structs =
      some ⟨(5, .word 256 false) :: m2AbsPtr.dN, 15 :: m2AbsPtr.dU, {}, [], 0, []⟩ ∧
    stmtOk m2Prog [] m2Body m2Rec m2Abs0
      ⟨0, .define 6 (.borrow ⟨.capabilityTarget 0, #[.field 0], 0⟩ .ref none)⟩
      [⟨[(12, .objRef (.int 256))], .objProj (.struct "layout_ca") (.var 10) [.imm 256 0]⟩] m2Structs =
      some ⟨(6, .obj (.word 256 false)) :: m2Abs0.dN, 12 :: m2Abs0.dU, {}, [], 0, []⟩ ∧
    stmtOk m2Prog [] m2Body m2Rec m2AbsScalarObj
      ⟨0, .define 2 (.load ⟨.capabilityTarget 6, #[], 0⟩ .copy)⟩
      [⟨[(13, .int 256)], .objLoad (.int 256) (.var 12)⟩] m2Structs =
      some ⟨(2, .word 256 false) :: m2AbsScalarObj.dN, 13 :: m2AbsScalarObj.dU, {}, [], 0, []⟩ ∧
    checkFns m2Prog m2Mod [m2Rec] = true := by
  decide +kernel

theorem m2_code_args_word_at_sim : FuncSim m2Prog m2Mod m2Rec :=
  checkFn_sound (by decide +kernel : checkFns m2Prog m2Mod [m2Rec] = true) List.mem_cons_self

/-- Refusals for `codeLoad1Ok` (wrong address space / wrong operand) and `objLoad2Ok` (wrong field / missing struct). -/
theorem reject_m2_obj_and_codeload :
    stmtOk m2Prog [] m2Body m2Rec
      ⟨[(4, .statePtr .storage)], [14], {}, [], 0, []⟩
      ⟨3, .define 5 (.load ⟨.deref 4, #[], 0⟩ .copy)⟩
      [⟨[(15, .int 256)], .base (.evm .codeLoad [.var 14])⟩] m2Structs = none ∧
    stmtOk m2Prog [] m2Body m2Rec m2AbsPtr
      ⟨3, .define 5 (.load ⟨.deref 4, #[], 0⟩ .copy)⟩
      [⟨[(15, .int 256)], .base (.evm .codeLoad [.var 99])⟩] m2Structs = none ∧
    stmtOk m2Prog [] m2Body m2Rec m2Abs0
      ⟨0, .define 2 (.load ⟨.capabilityTarget 0, #[.field 0], 0⟩ .copy)⟩
      [⟨[(12, .objRef (.int 256))], .objProj (.struct "layout_ca") (.var 10) [.imm 256 1]⟩,
       ⟨[(13, .int 256)], .objLoad (.int 256) (.var 12)⟩] m2Structs = none ∧
    stmtOk m2Prog [] m2Body m2Rec m2Abs0
      ⟨0, .define 2 (.load ⟨.capabilityTarget 0, #[.field 0], 0⟩ .copy)⟩
      [⟨[(12, .objRef (.int 256))], .objProj (.struct "missing") (.var 10) [.imm 256 0]⟩,
       ⟨[(13, .int 256)], .objLoad (.int 256) (.var 12)⟩] m2Structs = none := by
  decide +kernel

end Fe.Link2.Holder
