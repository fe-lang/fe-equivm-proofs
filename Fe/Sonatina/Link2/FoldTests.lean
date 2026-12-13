import Fe.Sonatina.Link2.RecordTests

/-!
# Folds against hazards (tip T4c1)

The fold kind of `stmtOk` (`foldOk`, `Link2/Templates.lean`): an N0 `define v = e` that no U instruction carries, whose
value the evaluator (`Fold.foldP`) computes from the values U holds as immediates, held as an immediate of that value.
Each hazard below is decided by the kernel on Reader's program (corpus v25 `top265-O0/const_trait_provider_contract`,
`RecordTests.lean`'s fixtures), against the bodies as the program has them (N0) and plans as the reader renames them.

- A plan accepted only by folds: `<ReaderMsg::Stored as Decode<Sol>>::decode_from`, whose `aggregateMake` of no field
  N2 folded to a constant that U holds nowhere.
- The evaluator runs a call: `<usize as Bounded>::max` (a constant and the intrinsic `__bitnot_usize`, whose parameter is
  a view given the value).
- Hazards, each refused: a wrong constant; a `define` that panics (a checked add that overflows); dropped statements
  with an effect, an allocation or an access (`checkIndex`, a call with an effect argument, an element read); a callee
  that allocates (`sum`'s local slot: the plan of `recv0::arm1`, which N2 folds to `5`) or takes a capability
  (`MemSlice<u8>::len`'s view); fuel exhausted (a callee that loops); a value U holds in a register, as a value read
  from a cell is (the evaluator reads no place); two N0 values the renaming sends to one U immediate where they differ.
- A renaming that disagrees with the record's `correspondence` is harmless: whatever plan the reader makes, the checker
  decides it on its own (`checkFn` reads neither N2 nor `correspondence`).  The alignments of `recv0::arm1`'s two bodies
  with the record's pair, with none and with a wrong one give the plan the checker refuses or no plan; with `sum`
  returning `5`, the plans of each alignment the reader can make (the statement paired, or dropped with the value its
  evaluation gives) are accepted or refused by the value U holds.  (The reader compares the evaluator's value with N2's
  constant by `Value`'s derived `BEq`, an `opaque` function the kernel does not reduce: those alignments are given
  directly.)
-/

namespace Fe.Link2.Reader

open Fe.IR Fe.Sem Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

/-- The `i`th statement of a body's first block. -/
def stmtAt (b : Body) (i : Nat) : Statement := ((b.blocks[0]?).bind (·.statements[i]?)).getD ⟨0, .end 0⟩

/-- The body of `func` in a program. -/
def bodyOf (P : Program) (func : FuncId) : Body := ((P.funcs[func]?).bind Func.body?).getD default

/-- `recv0::arm1`: `define 0 = sum()`, `return 0`. -/
def arm1 : Body := bodyOf P P.fn.«const_trait_provider_contract::Reader::recv<const_trait_provider_contract::ReaderMsg::Runtime>».id

/-- `recv0::arm2`: three array elements summed, `define 7 = 4 + 6` (statement 9) and `define 10 = 7 + 9` (statement
    13), checked `u256` adds; each element read (`projectValue`, statements 5, 8, 12) after its `checkIndex` (4, 7,
    11). -/
def arm2 : Body := bodyOf P P.fn.«const_trait_provider_contract::Reader::recv<const_trait_provider_contract::ReaderMsg::Length>».id

/-- `sum`: an array in a local slot (root 0), then a call of `ends` with an effect argument on it (statement 8). -/
def sumBody : Body := bodyOf P P.fn.«const_trait_provider_contract::sum».id

/-- A plan of `recv0::arm2` holding the N0 values `vals` as it says. -/
def arm2With (vals : List (Nat × ValSrc)) : FnRec := { records.«__Reader_recv_0_2» with values := vals }

def word (n : Nat) : ValSrc := .imm 256 n

/-- The checker's state with the N values `dN` defined, each a `u256` (as every value below is), no U value bound, no
    slot state. -/
def defd (dN : List ValueId) : Abs := { dN := dN.map (·, .word 256 false), dU := [], slots := {} }

/-! ## Accepted -/

/-- The plan of `Stored`'s `decode_from`, which N2 folds to a constant struct of no field, is accepted. -/
theorem accept_decodeFrom : checkFns P irU.module [records.«impl_trait_Stored__decode_from__g8f43»] = true := by
  decide +kernel

/-- The evaluator runs `<usize as Bounded>::max`: `!0`, `2^256 - 1`. -/
theorem eval_usizeMax :
    (match Fold.callP P Fold.foldFuel lib.fn.«<usize as core::num::Bounded>::max».id #[] with
      | some (.int n) => decide (n = 2 ^ 256 - 1)
      | _ => false) = true := by
  decide +kernel

/-- `1 + 1` held as `2`: accepted. -/
theorem accept_add :
    stmtOk P [] arm2 (arm2With [(4, word 1), (6, word 1), (7, word 2)]) (defd [4, 6]) (stmtAt arm2 9) [] =
    some (defd [7, 4, 6]) := by
  decide +kernel

/-! ## Hazards -/

/-- A wrong constant: `1 + 1` held as `3`. -/
theorem reject_wrongConst :
    stmtOk P [] arm2 (arm2With [(4, word 1), (6, word 1), (7, word 3)]) (defd [4, 6]) (stmtAt arm2 9) [] = none := by
  decide +kernel

/-- A `define` that panics: `(2^256 - 1) + 1`, checked, held as its wrapped value `0`. -/
theorem reject_panics :
    stmtOk P [] arm2 (arm2With [(4, word (2 ^ 256 - 1)), (6, word 1), (7, word 0)]) (defd [4, 6]) (stmtAt arm2 9) [] =
      none := by
  decide +kernel

/-- A dropped access check: `checkIndex` carried by no instruction when out of bounds or non-constant. -/
theorem reject_droppedCheck :
    stmtOk P [] arm2 (arm2With [(3, word 3)]) (defd [3]) (stmtAt arm2 4) [] = none ∧
    stmtOk P [] arm2 (arm2With [(3, .value 0)]) (defd [3]) (stmtAt arm2 4) [] = none := by
  decide +kernel

/-- A dropped access: an array element read (`projectValue`), held as the immediate N2 folds it to. -/
theorem reject_droppedRead :
    stmtOk P [] arm2 (arm2With [(3, word 0), (4, word 1)]) (defd [3]) (stmtAt arm2 5) [] = none := by
  decide +kernel

/-- A dropped call with an effect argument (`sum`'s call of `ends` on its local slot). -/
theorem reject_droppedEffect :
    stmtOk P [] sumBody { records.«__Reader_recv_0_1» with values := [(7, word 5)] } (defd []) (stmtAt sumBody 8) [] =
      none := by
  decide +kernel

/-- A callee that allocates: `sum` stores its array in a local slot.  N2 folds `recv0::arm1`'s call to `5`; the
    checker refuses the plan. -/
theorem reject_allocates : checkFns P irU.module [records.«__Reader_recv_0_1»] = false := by decide +kernel

/-- `recv0::arm1`'s plan holds the call's value as the immediate `5`. -/
theorem arm1_values : records.«__Reader_recv_0_1».values = [(0, word 5)] := rfl

/-- A callee that takes a capability: `MemSlice<u8>::len`'s parameter is a view. -/
theorem reject_capability :
    (Fold.callP P Fold.foldFuel lib.fn.«core::ptr::MemSlice<u8>::len».id #[.agg #[.int 0, .int 1]]).isNone = true := by
  decide +kernel

/-- `P` with `sum`'s body replaced by `b`. -/
def withSum (b : Body) : Program :=
  { P with funcs := P.funcs.modify P.fn.«const_trait_provider_contract::sum».id fun f =>
      { f with kind := match f.kind with
        | .body owner projection dropImpl result _ => .body owner projection dropImpl result b
        | k => k } }

/-- A body of no value that jumps to itself. -/
def loopBody : Body :=
  { sumBody with roots := #[], values := #[], blocks := #[⟨#[], #[], .goto ⟨0, #[]⟩⟩] }

/-- A body that returns the `u256` `5`: `sum`'s first statement's type, no root. -/
def fiveBody : Body :=
  { sumBody with
    roots := #[], values := #[sumBody.values[0]!],
    blocks := #[⟨#[], #[⟨0, .define 0 (.const (.value (.int (sumBody.values[0]!.ty) ⟨5⟩)))⟩],
      .return (some ⟨0, .copy⟩)⟩] }

/-- Fuel exhausted: with `sum` a loop, the evaluator runs out of fuel and the checker refuses. -/
theorem reject_fuel :
    stmtOk (withSum loopBody) [] arm1 records.«__Reader_recv_0_1» (defd []) (stmtAt arm1 0) [] = none := by
  decide +kernel

/-- With `sum` returning `5` and allocating nothing, the same plan is accepted. -/
theorem accept_five :
    stmtOk (withSum fiveBody) [] arm1 records.«__Reader_recv_0_1» (defd []) (stmtAt arm1 0) [] = some (defd [0]) := by
  decide +kernel

/-- An operand U holds in a register (as it holds a value read from a cell), not as an immediate: the evaluator does not
    know it. -/
theorem reject_register :
    stmtOk P [] arm2 (arm2With [(4, .value 3), (6, word 1), (7, word 2)]) (defd [4, 6]) (stmtAt arm2 9) [] = none := by
  decide +kernel

/-- Two N0 values sent to one U immediate where they differ: `7 = 1 + 1` and `10 = 7 + 1` both held as `2`; the first is
    accepted, the second refused. -/
theorem reject_merged :
    (stmtOk P [] arm2 (arm2With [(4, word 1), (6, word 1), (7, word 2), (9, word 1), (10, word 2)]) (defd [4, 6, 9])
        (stmtAt arm2 9) [] = some (defd [7, 4, 6, 9])) ∧
      stmtOk P [] arm2 (arm2With [(4, word 1), (6, word 1), (7, word 2), (9, word 1), (10, word 2)]) (defd [7, 4, 6, 9])
        (stmtAt arm2 13) [] = none := by
  decide +kernel

/-! ## A renaming that disagrees with `correspondence` -/

/-- N2 of `recv0::arm1`, as the record has it: `define 0 = 5`, `return 0`. -/
def arm1N2 : Body :=
  { arm1 with blocks := #[⟨#[], #[⟨0, .define 0 (.const (.value (.int (arm1.values[0]!.ty) ⟨5⟩)))⟩],
      .return (some ⟨0, .copy⟩)⟩] }

/-- The plan the reader makes of `recv0::arm1` with the alignment of N0 and N2 under the pairs `corr`, if any. -/
def arm1Renamed (corr : List (Nat × Nat)) : Option FnRec :=
  (Read.align P arm1 arm1N2 corr).toOption.map (Read.rename P arm1 · records.«__Reader_recv_0_1»)

/-- The record's pair gives the plan the checker refuses (`sum` allocates); no pair, or a wrong one, no plan: N2's
    statement is left unmatched. -/
theorem corr_sum :
    (arm1Renamed [(0, 0)]).map (fun r => checkFns P irU.module [r]) = some false ∧ (arm1Renamed []).isNone = true ∧
      (arm1Renamed [(0, 1)]).isNone = true := by
  decide +kernel

/-- An alignment of `recv0::arm1`'s statement 0: paired with N2's (the value renamed to N2's 0), or dropped with the
    value `x` the reader's evaluation gave it. -/
def arm1Align (paired : Bool) (x : Int) : Read.Align :=
  { vals := if paired then Std.HashMap.ofList [(0, 0)] else {}
    stmts := [(0, [(0, if paired then some 0 else none)])]
    known := Std.HashMap.ofList [(0, .int x)] }

/-- With `sum` returning `5`, whatever the alignment, the checker decides the plan by the value U holds: paired, or
    dropped with the value `5`, accepted; dropped with a wrong value, refused. -/
theorem corr_five :
    checkFns (withSum fiveBody) irU.module [Read.rename P arm1 (arm1Align true 5) records.«__Reader_recv_0_1»] =
      true ∧
      checkFns (withSum fiveBody) irU.module [Read.rename P arm1 (arm1Align false 5) records.«__Reader_recv_0_1»] =
        true ∧
      checkFns (withSum fiveBody) irU.module [Read.rename P arm1 (arm1Align false 6) records.«__Reader_recv_0_1»] =
        false := by
  decide +kernel

end Fe.Link2.Reader
