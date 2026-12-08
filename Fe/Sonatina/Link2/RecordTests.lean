import Fe.Sonatina.Link2.FuncSim
import Fe.Sonatina.Link2.Read
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.IR.Load

/-!
# The compiler's record as read: classes from N types, and a plan of the folded body (tip T4b)

`Reader` (corpus v23 `top265-O0/const_trait_provider_contract/Reader`, `-O0`; fixtures in `Link2/Tests/`).

- The record marks the classes it has no `Class` for `{"unsupported": kind}`; the reader takes each from the value's N
  type (`Read.resolve`, `Read.effectClass`) when the compiler's kind is that class's.  Three of Reader's: a struct by
  value (`aggregate`), a `view` of one (`aggregate`, the compiler strips views), and `mut Evm` (`providerRef`).
- The plan of `__Reader_recv_0_2` (`recv0::arm2`) places the statements of the body the compiler folded (the record's
  N2, statements 0 to 10, 9 and 10 the constants 1 and 3), which U computes as `return 3.i256`.  The spec-ir's body
  has three more statements, 11 to 13 (the last `checkIndex`, its `projectValue` and the checked `add` whose result
  the arm returns), which the plan does not place: until the checker reads N2 (R1, tip T4c1), it refuses the plan.
-/

namespace Fe.Link2.Reader

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

fe_library lib from "Fe/Sonatina/Link2/Tests/Reader.O0.spec-ir.library.json"
fe_program P from "Fe/Sonatina/Link2/Tests/Reader.O0.spec-ir.json" using lib

select_fixture ir "Fe/Sonatina/Link2/Tests/Reader.O0.sidecar.json"
select_unoptimized irU "Fe/Sonatina/Link2/Tests/Reader.O0.sidecar.json" like ir

/- The compiler's lowering record of the same compile (`Tests/Reader.O0.link2.json`, corpus v23's). -/
link2_plan records from "Fe/Sonatina/Link2/Tests/Reader.O0.link2.json"
  for P from "Fe/Sonatina/Link2/Tests/Reader.O0.spec-ir.json" using lib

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

/-! ## A plan of the folded body -/

/-- The plan of `__Reader_recv_0_2` places statements 0 to 10 only. -/
theorem omits : records.«__Reader_recv_0_2».stmts.map (·.1) = List.range 11 := rfl

/-- The checker, against the spec-ir's body, refuses it. -/
theorem reject_omitted : checkFn P irU.module records.«__Reader_recv_0_2» = false := by decide +kernel

end Fe.Link2.Reader
