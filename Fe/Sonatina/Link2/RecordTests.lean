import Fe.Sonatina.Link2.FuncSim
import Fe.Sonatina.Link2.Read
import Fe.Sonatina.Stage3.Steps.SelectExamples
import Fe.IR.Load

/-!
# The compiler's record as read: classes from N types, gaps in dead code, and a plan of the folded body renamed

`Reader` (corpus v25 `top265-O0/const_trait_provider_contract/Reader`, `-O0`, record version 3; fixtures in
`Link2/Tests/`, the sidecar byte-identical to the corpus's).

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

/- The compiler's lowering record of the same compile (`Tests/Reader.O0.link2.json`, corpus v25's). -/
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

/-! ## Record version 3: the reference classes

The writer's four new class shapes read, strictly, as the kind a plan had before (`{"unsupported": kind}`), so each plan
is refused for the reason it was; but a reference to a whole immutable field reads as `.stateRef .code`.  The record's version is 3 only. -/

open Lean in
/-- The kind the reader gives the class of JSON text `s`, or none if it refuses it. -/
def kindOf (s : String) : Option String :=
  match Json.parse s >>= Read.cls with
  | .ok (.kind k) => some k
  | _ => none

open Lean in
/-- The JSON text `s` reads as the class of a reference into code, a whole immutable field. -/
def isCodeRef (s : String) : Bool :=
  match Json.parse s >>= Read.cls with
  | .ok (.known c) => decide (c = .stateRef .code)
  | _ => false

private def laneJson : String := "{\"lane\": {\"offset\": 1, \"width\": 2, \"shared\": true}}"

#guard kindOf "{\"scalar\": {\"role\": \"pointer\", \"space\": \"memory\", \"word\": {\"bits\": 256, \"signed\": false}}}" == some "scalar"
#guard isCodeRef "{\"providerRef\": {\"space\": \"code\", \"view\": \"whole\"}}"
#guard kindOf "{\"providerRef\": {\"space\": \"code\", \"view\": {\"variant\": 1}}}" == some "providerRef"
#guard kindOf s!"\{\"providerRef\": \{\"space\": \"storage\", \"view\": {laneJson}}}" == some "providerRef"
#guard kindOf s!"\{\"providerRef\": \{\"space\": \"transient\", \"view\": {laneJson}}}" == some "providerRef"
private def isObjRef (s : String) : Bool :=
  match Lean.Json.parse s >>= Read.cls with
  | .ok .objRef => true
  | _ => false

#guard kindOf "{\"constRef\": {\"view\": \"whole\"}}" == some "constRef"
#guard isObjRef "{\"objectRef\": {\"view\": \"whole\"}}" == true
#guard kindOf "{\"objectRef\": {\"view\": {\"variant\": 0}}}" == some "objectRef"
#guard kindOf s!"\{\"objectRef\": \{\"view\": {laneJson}}}" == some "objectRef"
-- the shapes the writer has no use for, and every other deviation, are refused
#guard kindOf "{\"scalar\": {\"role\": \"plain\", \"space\": \"memory\", \"word\": {\"bits\": 256, \"signed\": false}}}" == none
#guard kindOf "{\"scalar\": {\"role\": \"pointer\", \"space\": \"storage\", \"word\": {\"bits\": 256, \"signed\": false}}}" == none
#guard kindOf "{\"scalar\": {\"role\": \"pointer\", \"space\": \"memory\", \"word\": {\"bits\": \"256\", \"signed\": false}}}" == none
#guard kindOf "{\"scalar\": {\"role\": \"pointer\", \"space\": \"memory\"}}" == none
#guard kindOf "{\"scalar\": {\"role\": \"pointer\", \"space\": \"memory\", \"word\": {\"bits\": 256, \"signed\": false}, \"x\": 1}}" == none
#guard kindOf "{\"providerRef\": {\"space\": \"memory\", \"view\": \"whole\"}}" == none
#guard kindOf "{\"providerRef\": {\"space\": \"calldata\", \"view\": \"whole\"}}" == none
#guard kindOf "{\"providerRef\": {\"space\": \"storage\", \"view\": \"whole\"}}" == none
#guard kindOf s!"\{\"providerRef\": \{\"space\": \"calldata\", \"view\": {laneJson}}}" == none
#guard kindOf "{\"providerRef\": {\"space\": \"code\"}}" == none
#guard kindOf "{\"providerRef\": \"code\"}" == none
#guard kindOf "{\"constRef\": {\"view\": \"partial\"}}" == none
#guard kindOf "{\"constRef\": {}}" == none
#guard kindOf "{\"objectRef\": {\"view\": \"whole\", \"x\": 1}}" == none
#guard kindOf "{\"objectRef\": {\"view\": {\"lane\": {\"offset\": 1, \"width\": 2}}}}" == none
#guard kindOf "{\"objectRef\": {\"view\": {\"variant\": \"0\"}}}" == none
-- the older shapes still read as they did
#guard kindOf "{\"unsupported\": \"objectRef\"}" == some "objectRef"
#guard kindOf "{\"unsupported\": \"scalar\"}" == some "scalar"
#guard kindOf "{\"unsupported\": \"view\"}" == none

open Lean in
/-- The plans of an empty lowering record of version `v`, read against Reader's program. -/
def emptyRecord (v : Nat) : Except String (List (String × Except String FnRec)) :=
  Read.planOf P (fun _ => none) pure irU.module
    s!"\{\"version\": {v}, \"object\": \"C\", \"specIrError\": null, \"bodies\": [], \"plans\": []}"

#guard (emptyRecord 3).isOk
#guard (emptyRecord 2) matches .error "lowering record version 2, this reader reads 3"
#guard (emptyRecord 4) matches .error "lowering record version 4, this reader reads 3"


/-! ## Capability-target alias completion (`Read.completeCapAliases`) -/

section
open Fe.IR

private def aliasProg : Program :=
  let mkTy (name : String) (kind : TyKind) (pinned : Option AddressSpace := none) : TypeInfo :=
    { (default : TypeInfo) with name, kind, pinned }
  { (default : Program) with
    types := #[
      mkTy "u256" (.int 256 false),                          -- 0: non-zero-sized
      mkTy "Evm" (.struct #[]),                              -- 1: zero-sized
      mkTy "StorageMap" (.struct #[]) (some .storage),       -- 2: pinned, non-zero-sized
      mkTy "ref u256" (.capability .ref 0),                  -- 3
      mkTy "view u256" (.capability .view 0),                -- 4
      mkTy "mut Evm" (.capability .mut 1),                   -- 5
      mkTy "view Evm" (.capability .view 1),                 -- 6
      mkTy "ref StorageMap" (.capability .ref 2),            -- 7
      mkTy "view StorageMap" (.capability .view 2)           -- 8
    ] }

private def mkPlace (base : PlaceBase) (ty : TypeId) (path : Path := #[]) : IR.Place := ⟨base, path, ty⟩

private def aliasBody : Body :=
  let v := fun ty : TypeId => { (default : ValueInfo) with ty }
  { (default : Body) with
    values := #[
      v 3, -- 0: ref u256 (carrier, held as value 10)
      v 4, -- 1: view u256 (omitted, 0 insts, chained from 2 in block 1 -> filled)
      v 4, -- 2: view u256 (omitted, 0 insts, from 0 -> filled)
      v 7, -- 3: ref StorageMap (carrier, held as value 11)
      v 8, -- 4: view StorageMap (omitted, 0 insts, from 3 -> filled)
      v 5, -- 5: mut Evm (carrier, held as value 12)
      v 6, -- 6: view Evm (zero-sized target -> MUST stay omitted!)
      v 4, -- 7: view u256 (nonzero U insts -> MUST stay omitted!)
      v 4, -- 8: view u256 (non-empty path -> MUST stay omitted!)
      v 4, -- 9: view u256 (carrier 10 is .erased -> MUST stay omitted!)
      v 5, -- 10: mut Evm (.erased carrier)
      v 4, -- 11: view u256 (from root 0 -> MUST stay omitted!)
      v 4  -- 12: view u256 (already mapped to .value 99 -> MUST stay .value 99!)
    ],
    blocks := #[
      ⟨#[], #[
        ⟨0, .define 1 (.makeView (mkPlace (.capabilityTarget 2) 0) .read)⟩,
        ⟨1, .define 4 (.borrow (mkPlace (.capabilityTarget 3) 2) .ref none)⟩,
        ⟨2, .define 6 (.makeView (mkPlace (.capabilityTarget 5) 1) .read)⟩,
        ⟨3, .define 7 (.makeView (mkPlace (.capabilityTarget 0) 0) .read)⟩,
        ⟨4, .define 8 (.makeView (mkPlace (.capabilityTarget 0) 0 #[.field 0]) .read)⟩,
        ⟨5, .define 9 (.makeView (mkPlace (.capabilityTarget 10) 0) .read)⟩,
        ⟨6, .define 11 (.makeView (mkPlace (.root 0) 0) .read)⟩,
        ⟨7, .define 12 (.makeView (mkPlace (.capabilityTarget 0) 0) .read)⟩
      ], .unreachable⟩,
      ⟨#[], #[
        ⟨8, .define 2 (.makeView (mkPlace (.capabilityTarget 0) 0) .read)⟩
      ], .unreachable⟩
    ] }

private def aliasRec : FnRec :=
  { FnRec.ofEntry "alias_test" .initRoot with
    values := [(0, .value 10), (3, .value 11), (5, .value 12), (10, .erased), (12, .value 99)],
    stmts := [
      (0, [⟨1, 0, 0⟩]), (1, [⟨1, 0, 0⟩]), (2, [⟨1, 0, 0⟩]),
      (3, [⟨1, 0, 1⟩]), (4, [⟨1, 0, 0⟩]), (5, [⟨1, 0, 0⟩]),
      (6, [⟨1, 0, 0⟩]), (7, [⟨1, 0, 0⟩]), (8, [⟨1, 0, 0⟩])
    ] }

private def aliasCompleted : FnRec := Read.completeCapAliases aliasProg aliasBody aliasRec

-- `completeCapAliases` fills omitted 0-instruction `makeView`/`borrow` aliases (including chained out-of-order
-- aliases and pinned zero-field storage structs), while leaving zero-sized (`view Evm`), erased-carrier, nonzero-inst,
-- non-empty-path, root-based, and already-mapped entries untouched.
#guard aliasCompleted.val 1 == some (.var 10)
#guard aliasCompleted.val 2 == some (.var 10)
#guard aliasCompleted.val 4 == some (.var 11)
#guard aliasCompleted.val 6 == none
#guard aliasCompleted.val 7 == none
#guard aliasCompleted.val 8 == none
#guard aliasCompleted.val 9 == none
#guard aliasCompleted.val 11 == none
#guard aliasCompleted.val 12 == some (.var 99)

end

end Fe.Link2.Reader
