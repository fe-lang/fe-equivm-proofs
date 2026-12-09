import Fe.Sonatina.Link2.FuncSim
import Fe.Sonatina.Link2.Read
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.IR.Load

/-!
# The compiler's record as read: classes from N types, gaps in dead code, and a plan of the folded body renamed

`Reader` (corpus v23-l2 `top265-O0/const_trait_provider_contract/Reader`, `-O0`, record version 2; fixtures in
`Link2/Tests/`, the sidecar byte-identical to corpus v23's).

- The record marks the classes it has no `Class` for `{"unsupported": kind}`; the reader takes each from the value's N
  type (`Read.resolve`, `Read.effectClass`) when the compiler's kind is that class's.  Three of Reader's: a struct by
  value (`aggregate`), a `view` of one (`aggregate`, the compiler strips views), and `mut Evm` (`providerRef`).
- The compiler's plan of `__Reader_recv_0_2` (`recv0::arm2`) numbers the statements of the body it folded (the
  record's N2, statements 0 to 10, 9 and 10 the constants 1 and 3), which U computes as `return 3.i256`.  The reader
  renames it into the numbering of the spec-ir's body, N0, of 14 statements (tip T4c1, `Read.align`, `Read.rename`):
  the three `checkIndex` statements N2 dropped (4, 7 and 11) carried by no instruction, each other statement by its
  N2 partner's.  The checker refuses the plan: an instruction carries its statement 1, an `arrayRepeat`.
- `return_value<Sol, u256>`'s plan has gaps the compiler could not site (the inlined code of four projection calls,
  objects without a root), all of them in U blocks a branch on the immediate `1` never reaches; the reader reads it
  (`Read.gapsWhy`).  N2 folds a `not` that U computes in no instruction, which the checker now evaluates (a fold); it
  refuses the plan at the entry: its local slots, which U holds in SSA values, and its `mut Evm` input.
-/

namespace Fe.Link2.Reader

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

fe_library lib from "Fe/Sonatina/Link2/Tests/Reader.O0.spec-ir.library.json"
fe_program P from "Fe/Sonatina/Link2/Tests/Reader.O0.spec-ir.json" using lib

select_fixture ir "Fe/Sonatina/Link2/Tests/Reader.O0.sidecar.json"
select_unoptimized irU "Fe/Sonatina/Link2/Tests/Reader.O0.sidecar.json" like ir

/- The compiler's lowering record of the same compile (`Tests/Reader.O0.link2.json`, corpus v23-l2's). -/
link2_plan records from "Fe/Sonatina/Link2/Tests/Reader.O0.link2.json"
  for P from "Fe/Sonatina/Link2/Tests/Reader.O0.spec-ir.json" using lib
  on irU from "Fe/Sonatina/Link2/Tests/Reader.O0.sidecar.json"

/-! ## Classes from N types -/

/-- `<Evm as ContractHost>::input`'s result, the struct `CallData` by value (`aggregate`): an aggregate of its one
    field, a `u256`. -/
theorem input_ret : records.input.ret = .agg (.cons (.word 256 false) .nil) := rfl

/-- The argument of `decode_runtime_args<Evm, Sol, Runtime>`, `mut Evm` (`providerRef`): a reference to a zero-sized
    place. -/
theorem decodeArgs_params : records.«decode_runtime_args__gfd19».params = [⟨.param 0, .zeroRef⟩] := rfl

/-- `Stored`'s `decode_from<CallData>` takes a `view CallData` (`aggregate`: the compiler strips the view), a snapshot
    of the aggregate, and a `u256`. -/
theorem decodeFrom_params : records.«impl_trait_Stored__decode_from__g8f43».params.map (·.cls) =
    [.snap (.agg (.cons (.word 256 false) .nil)), .word 256 false] := rfl

/-! ## A plan of the folded body, renamed -/

/-- The plan of `__Reader_recv_0_2`, renamed, places all 14 statements of the spec-ir's body. -/
theorem places : records.«__Reader_recv_0_2».stmts.map (·.1) = List.range 14 := rfl

/-- The checkIndex statements N2 dropped (4, 7, 11), carried by no instruction. -/
theorem places_checks : [4, 7, 11].map (fun s => (records.«__Reader_recv_0_2».stmts.lookup s).map
    (·.map fun u => u.stop - u.start)) = [some [0], some [0], some [0]] := rfl

/-- The checker, against the spec-ir's body, refuses it. -/
theorem reject_arm2 : checkFns P irU.module [records.«__Reader_recv_0_2»] = false := by decide +kernel

/-! ## Gaps in dead code -/

/-- `return_value`'s U code: the branches on `1` of blocks 1 and 2 leave blocks 0, 1, 2 and 4 live, where block 4
    returns the word; every gap of its plan lies in the other 18 blocks, so the plan is read. -/
theorem returnValue_live : Read.liveUBlocks ((irU.module.func? "return_value").getD default) = [0, 1, 2, 4] := by
  decide +kernel

/-- Its record, read: the body takes two arguments, the `Evm` and the `u256`. -/
theorem returnValue_params : records.return_value.arity = 2 := rfl

/-- The checker, against the spec-ir's body, refuses it. -/
theorem reject_returnValue : checkFns P irU.module [records.return_value] = false := by decide +kernel

end Fe.Link2.Reader
