import Fe.Sonatina.Link2.FoldTests

/-!
# Calls against hazards (tip T4c3)

C1 (`callOk`, `Link2/Call.lean`) on Reader's program (corpus v23-l2 `top265-O0/const_trait_provider_contract`,
`RecordTests.lean`'s fixtures): `abi_payload_size`, whose body is `define 1 = call payload_size(0)`, `return 1`, and
whose U function is `v2 = call payload_size [v0]`, `ret [v2]`.  The callee's record `payload_size` lowers body 37 from
one parameter, its argument 0, a `u256`, and returns a `u256`.

- Accepted: the plan with its callee's (`checkFns` over both; `closure` gives that set), the simulation `checkFn_sound`
  gives for it, and the call statement alone.
- Refused, each a change to one thing the check reads: no record of the callee (in the set, or at all); a record that
  lowers another body, or takes no argument; a parameter that carries another argument, or an argument of another
  class, or an effect argument; a U operand other than the one holding the argument; more U arguments than parameters;
  an argument not yet defined; a result of another class than the callee returns; a result bound to a U value already
  bound, or to one the plan does not hold it in.
-/

namespace Fe.Link2.Reader

open Fe.IR Fe.Sem Fe.Sonatina Fe.Sonatina.H

/-- `abi_payload_size`'s plan. -/
def apsRec : FnRec := records.abi_payload_size

/-- `payload_size`'s plan: body 37, `param 0` a `u256`, returns a `u256`. -/
def psRec : FnRec := records.payload_size

/-- `abi_payload_size`'s body: `define 1 = call payload_size(0)`, `return 1`. -/
def apsBody : Body := bodyOf P (apsRec.func?.getD 0)

/-- U's call (by default the one U has: `v2 = call payload_size [v0]`). -/
def apsCall (ops : List Fe.Sonatina.Operand := [.var 0]) (dsts : List (Nat × Fe.Sonatina.Ty) := [(2, .int 256)]) :
    HStmt :=
  ⟨dsts, .base (.call "payload_size" ops)⟩

/-- The checker's state at the call: the argument defined, a `u256`, the U parameter bound. -/
def atCall : Abs := ⟨[(0, .word 256 false)], [0], {}⟩

/-- The call statement with the callee records `fns`, from the state `a`, against `i`. -/
def apsCallOk (fns : List FnRec) (a : Abs := atCall) (i : HStmt := apsCall) : Option Abs :=
  callOk P fns apsBody apsRec a (stmtAt apsBody 0) [i]

/-! ## Accepted -/

/-- The plan and its callee's, each accepted with the other. -/
theorem accept_aps : checkFns P irU.module [apsRec, psRec] = true := by
  decide +kernel

/-- What `checkFn_sound` gives `abi_payload_size`. -/
theorem aps_sim : FuncSim P irU.module apsRec :=
  checkFn_sound accept_aps List.mem_cons_self

/-- The call: the result defined, its U value bound. -/
theorem accept_call : apsCallOk [psRec] = some ⟨[(1, .word 256 false), (0, .word 256 false)], [2, 0], {}⟩ := by
  decide +kernel

/-! ## Hazards -/

/-- No record of the callee in the set: refused. -/
theorem reject_noRecordInSet : checkFns P irU.module [apsRec] = false := by
  decide +kernel

/-- No record of the callee at all: refused. -/
theorem reject_noRecord : apsCallOk [] = none := by
  decide +kernel

/-- The callee's record lowers another body: refused. -/
theorem reject_otherBody : apsCallOk [{ psRec with origin := .body 36 [.word 256 false] false }] = none := by
  decide +kernel

/-- The callee's record lowers a body of no argument: refused. -/
theorem reject_arity : apsCallOk [{ psRec with origin := .body 37 [] false }] = none := by
  decide +kernel

/-- The parameter carries another argument of the body: refused. -/
theorem reject_otherArg : apsCallOk [{ psRec with params := [⟨.param 1, .word 256 false⟩] }] = none := by
  decide +kernel

/-- The parameter is of another class than the argument: refused. -/
theorem reject_paramClass : apsCallOk [{ psRec with params := [⟨.param 0, .word 128 false⟩] }] = none := by
  decide +kernel

/-- The parameter carries an effect argument: refused. -/
theorem reject_effectParam : apsCallOk [{ psRec with params := [⟨.effect 0, .word 256 false⟩] }] = none := by
  decide +kernel

/-- U passes another operand than the one that holds the argument: refused. -/
theorem reject_otherOperand : apsCallOk [psRec] (i := apsCall [.imm 256 0]) = none := by
  decide +kernel

/-- U passes more arguments than the callee has parameters: refused. -/
theorem reject_extraOperand : apsCallOk [psRec] (i := apsCall [.var 0, .var 0]) = none := by
  decide +kernel

/-- The argument is not defined yet: refused. -/
theorem reject_undefined : apsCallOk [psRec] (a := ⟨[], [0], {}⟩) = none := by
  decide +kernel

/-- The checker's state gives the argument another class than the parameter's (its type's is the parameter's): the
    stored class is the one read, refused. -/
theorem reject_storedClass : apsCallOk [psRec] (a := ⟨[(0, .word 128 false)], [0], {}⟩) = none := by
  decide +kernel

/-- The result is of another class than the callee returns: refused. -/
theorem reject_retClass : apsCallOk [{ psRec with ret := .word 128 false }] = none := by
  decide +kernel

/-- The result is bound to a U value already bound (the parameter's): refused. -/
theorem reject_rebound : apsCallOk [psRec] (i := apsCall (dsts := [(0, .int 256)])) = none := by
  decide +kernel

/-- The result is bound to a U value the plan does not hold it in: refused. -/
theorem reject_otherResult : apsCallOk [psRec] (i := apsCall (dsts := [(3, .int 256)])) = none := by
  decide +kernel

/-- The call defines nothing in U, but the plan holds the result: refused. -/
theorem reject_noResult : apsCallOk [psRec] (i := apsCall (dsts := [])) = none := by
  decide +kernel

end Fe.Link2.Reader
