import Fe.Sonatina.Link2.FoldTests

/-!
# Calls against hazards (tip T4c3)

C1 (`callOk`, `Link2/Call.lean`) on Reader's program (corpus v25 `top265-O0/const_trait_provider_contract`,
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
def atCall : Abs := ⟨[(0, .word 256 false)], [0], {}, [], 0, []⟩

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
theorem accept_call : apsCallOk [psRec] = some ⟨[(1, .word 256 false), (0, .word 256 false)], [2, 0], {}, [], 0, []⟩ := by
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
theorem reject_undefined : apsCallOk [psRec] (a := ⟨[], [0], {}, [], 0, []⟩) = none := by
  decide +kernel

/-- The checker's state gives the argument another class than the parameter's (its type's is the parameter's): the
    stored class is the one read, refused. -/
theorem reject_storedClass : apsCallOk [psRec] (a := ⟨[(0, .word 128 false)], [0], {}, [], 0, []⟩) = none := by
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


/-! ## Effect-argument forwarding -/

section EffectArgs

/-- `__Reader_recv_0_4`'s plan: forwards its storage provider root 0 to `ends`. -/
def recv4Rec : FnRec := records.«__Reader_recv_0_4»

/-- `ends`'s plan: takes `effect 0` of class `.stateRef .storage` in U parameter `v0`. -/
def endsRec : FnRec := records.ends

/-- `__Reader_recv_0_4`'s body: `define 0 = call ends() uses [root 0]`, `return 0`. -/
def recv4Body : Body := bodyOf P (recv4Rec.func?.getD 0)

/-- `ends`'s `FuncId` and body. -/
def endsFid : FuncId := endsRec.func?.getD 0
def endsBody : Body := bodyOf P endsFid

/-- U's call in `__Reader_recv_0_4`: `v2 = call ends [v0]`. -/
def recv4Call (ops : List Fe.Sonatina.Operand := [.var 0])
    (dsts : List (Nat × Fe.Sonatina.Ty) := [(2, .int 256)]) : HStmt :=
  ⟨dsts, .base (.call "ends" ops)⟩

/-- The checker's state at the call in `__Reader_recv_0_4`: parameter `v0` bound. -/
def atRecv4Call : Abs := ⟨[], [0], {}, [], 0, []⟩

def recv4CallOk (fns : List FnRec) (b : Body := recv4Body) (r : FnRec := recv4Rec) (a : Abs := atRecv4Call)
    (i : HStmt := recv4Call) : Option Abs :=
  callOk P fns b r a (stmtAt b 0) [i]

/-- Reader's real `__Reader_recv_0_4` plan is accepted by `checkFn` with `ends`'s record. -/
theorem accept_recv4_checkFn : checkFn P irU.module [recv4Rec, endsRec] recv4Rec = true := by
  decide +kernel

/-- Forwarding a storage provider root (`__Reader_recv_0_4` → `ends`). -/
theorem accept_recv4_call : recv4CallOk [endsRec] = some ⟨[(0, .word 256 false)], [2, 0], {}, [], 0, []⟩ := by
  decide +kernel

/-! ### Soundness (`checkFns` + `checkFn_sound`) with effect-argument forwarding -/

def u256Ty : TypeId := (recv4Body.values[0]!).ty

def endsStubBody : Body :=
  { endsBody with
    values := #[{ definition := .statement 0 0, «mutable» := false, name := none, ty := u256Ty }]
    blocks := #[⟨#[], #[⟨0, .define 0 (.const (.value (.int u256Ty ⟨42⟩)))⟩], .return (some ⟨0, .copy⟩)⟩] }

def endsStubRec : FnRec :=
  { endsRec with
    blocks := [(0, [1])]
    helpers := []
    values := [(0, .imm 256 42)]
    stmts := [(0, [⟨1, 0, 0⟩])]
    phis := []
    edges := []
    sides := []
    terms := [(0, [])] }

def endsStubHFunc : HFunc :=
  { name := "ends"
    params := [(0, .int 256)]
    rets := [.int 256]
    blocks := [⟨0, [], [], .base (.jump 1)⟩, ⟨1, [], [], .base (.ret [.imm 256 42])⟩] }

def P_eff : Program :=
  { P with funcs := P.funcs.setIfInBounds endsFid ⟨"ends", true, .body .func false false u256Ty endsStubBody⟩ }

def m_eff : HModule :=
  { irU.module with funcs := irU.module.funcs.map fun f => if f.name == "ends" then endsStubHFunc else f }

/-- Both caller and callee accepted together (`checkFns`): forwarding storage provider root effect. -/
theorem accept_eff_fns : checkFns P_eff m_eff [recv4Rec, endsStubRec] = true := by
  decide +kernel

/-- `checkFn_sound` yields `FuncSim` for `__Reader_recv_0_4` forwarding its storage provider root. -/
theorem eff_sim : FuncSim P_eff m_eff recv4Rec :=
  checkFn_sound accept_eff_fns List.mem_cons_self

def emptyRootTy : TypeId :=
  (P.types.toList.findIdx? fun t => match t.kind with | .item => true | .struct fs => fs.isEmpty | _ => false).getD 0

def tableTy : TypeId := recv4Body.roots[0]!.ty

def viewTableTy : TypeId := endsBody.values[1]!.ty

def rootProvRoot : RootInfo :=
  ⟨.provider ⟨1, emptyRootTy, true, .rootProvider, .rootObject, .memory, none⟩, emptyRootTy, .memory, true⟩

def recv4RootProvBody : Body :=
  let st0 := match (stmtAt recv4Body 0).kind with
    | .define v (.call sp f args effs) =>
      let ea1 : EffectArg := ⟨1, ⟨.root 1, #[], emptyRootTy⟩, false, none, none⟩
      ⟨0, .define v (.call sp f args (effs.push ea1))⟩
    | k => ⟨0, k⟩
  { recv4Body with
    roots := recv4Body.roots.push rootProvRoot
    blocks := recv4Body.blocks.setIfInBounds 0 { recv4Body.blocks[0]! with statements := #[st0] } }

def recv4RootProvRec : FnRec :=
  { recv4Rec with roots := recv4Rec.roots ++ [(1, .erased)] }

def P_rootProv : Program :=
  { P_eff with
    funcs := P_eff.funcs.setIfInBounds (recv4Rec.func?.getD 0)
      ⟨"__Reader_recv_0_4", true, .body .func false false u256Ty recv4RootProvBody⟩ }

/-- Both caller and callee accepted together (`checkFns`): forwarding storage root + erased `rootProvider` effect. -/
theorem accept_rootProv_fns : checkFns P_rootProv m_eff [recv4RootProvRec, endsStubRec] = true := by
  decide +kernel

/-- `checkFn_sound` yields `FuncSim` when forwarding an erased `rootProvider` effect alongside a storage root. -/
theorem rootProv_sim : FuncSim P_rootProv m_eff recv4RootProvRec :=
  checkFn_sound accept_rootProv_fns List.mem_cons_self

/-! ### Additional accepted effect forms -/

def withEffPlace (b : Body) (pl : Place) : Body :=
  let st0 := match (stmtAt b 0).kind with
    | .define v (.call sp f args _) =>
      ⟨0, .define v (.call sp f args #[⟨0, pl, false, none, none⟩])⟩
    | k => ⟨0, k⟩
  { b with blocks := b.blocks.setIfInBounds 0 { b.blocks[0]! with statements := #[st0] } }

/-- Forwarding a storage provider root at field 0 with slot offset 0 (`fieldZeroRef?`). -/
theorem accept_effField0 :
    recv4CallOk [endsRec] (b := withEffPlace recv4Body ⟨.root 0, #[.field 0], tableTy⟩) =
      some ⟨[(0, .word 256 false)], [2, 0], {}, [], 0, []⟩ := by
  decide +kernel

/-- Forwarding an erased `rootProvider` effect alone (callee takes no U operand for it). -/
def erasedCalleeRec : FnRec := { endsRec with params := [], roots := [] }

theorem accept_effRootProv :
    recv4CallOk [erasedCalleeRec]
      (b := { withEffPlace recv4Body ⟨.root 0, #[], emptyRootTy⟩ with roots := #[rootProvRoot] })
      (r := { recv4Rec with roots := [(0, .erased)] })
      (a := ⟨[], [], {}, [], 0, []⟩)
      (i := recv4Call (ops := [])) = some ⟨[(0, .word 256 false)], [2], {}, [], 0, []⟩ := by
  decide +kernel

/-- Forwarding a `stateRef` value effect (`.capabilityTarget 1` of class `.stateRef .storage`, type `view Table` = 7). -/
def capTargetBody : Body :=
  { withEffPlace recv4Body ⟨.capabilityTarget 1, #[], tableTy⟩ with
    values := #[recv4Body.values[0]!, ⟨viewTableTy, false, .entryParam 0, none⟩] }

def capTargetRec : FnRec :=
  { recv4Rec with values := [(0, .value 2), (1, .value 0)] }

theorem accept_effStateRefCap :
    recv4CallOk [endsRec] (b := capTargetBody) (r := capTargetRec)
      (a := ⟨[(1, .stateRef .storage)], [0], {}, [], 0, []⟩) =
      some ⟨[(0, .word 256 false), (1, .stateRef .storage)], [2, 0], {}, [], 0, []⟩ := by
  decide +kernel

/-! ### Effect-argument hazards (refused) -/

/-- Wrong provider id (`bindingIdx` 0 vs callee expecting `effect 1`): refused. -/
theorem reject_effWrongProvider :
    recv4CallOk [{ endsRec with params := [⟨.effect 1, .stateRef .storage⟩] }] = none := by
  decide +kernel

/-- Mismatched effect space (callee expects `.transient`, caller provides `.storage`): refused. -/
theorem reject_effSpaceMismatch :
    recv4CallOk [{ endsRec with params := [⟨.effect 0, .stateRef .transient⟩] }] = none := by
  decide +kernel

/-- Missing effect argument (`effs = #[]` while callee expects `effect 0`): refused. -/
theorem reject_effMissing :
    recv4CallOk [endsRec]
      (b := { recv4Body with
        blocks := recv4Body.blocks.setIfInBounds 0
          { recv4Body.blocks[0]! with
            statements := #[⟨0, .define 0 (.call "" endsFid #[] #[])⟩] } }) = none := by
  decide +kernel

/-- Wrong U operand for effect parameter (U passes `v5` instead of `v0`): refused. -/
theorem reject_effWrongOperand :
    recv4CallOk [endsRec] (i := recv4Call (ops := [.var 5])) = none := by
  decide +kernel

/-- Non-`rootProvider` root held as `erased` in U: refused. -/
theorem reject_effNonProviderErased :
    recv4CallOk [erasedCalleeRec]
      (r := { recv4Rec with roots := [(0, .erased)] })
      (i := recv4Call (ops := [])) = none := by
  decide +kernel

/-- Local slot root (`ssa`) forwarded as an effect argument: refused. -/
theorem reject_effSsaRoot :
    recv4CallOk [erasedCalleeRec]
      (b := { recv4Body with roots := #[⟨.localSlot none, 6, .storage, true⟩] })
      (r := { recv4Rec with roots := [(0, .ssa)] })
      (i := recv4Call (ops := [])) = none := by
  decide +kernel

/-- `rootProvider` with non-empty place path: refused. -/
theorem reject_effRootProvPath :
    recv4CallOk [erasedCalleeRec]
      (b := { withEffPlace recv4Body ⟨.root 0, #[.field 0], tableTy⟩ with roots := #[rootProvRoot] })
      (r := { recv4Rec with roots := [(0, .erased)] })
      (i := recv4Call (ops := [])) = none := by
  decide +kernel

/-- `rootProvider` erased root when callee tries to bind a U parameter for it: refused. -/
theorem reject_effRootProvParam :
    recv4CallOk [endsRec]
      (b := { withEffPlace recv4Body ⟨.root 0, #[], emptyRootTy⟩ with roots := #[rootProvRoot] })
      (r := { recv4Rec with roots := [(0, .erased)] }) = none := by
  decide +kernel

/-- `.capabilityTarget` with class `.zeroRef` (not `.stateRef`): refused. -/
theorem reject_effCapZeroRef :
    recv4CallOk [endsRec] (b := capTargetBody) (r := capTargetRec)
      (a := ⟨[(1, .zeroRef)], [0], {}, [], 0, []⟩) = none := by
  decide +kernel

/-- `.capabilityTarget` with non-empty place path: refused. -/
theorem reject_effCapPath :
    recv4CallOk [endsRec]
      (b := { capTargetBody with
        blocks := capTargetBody.blocks.setIfInBounds 0
          { capTargetBody.blocks[0]! with statements :=
            #[⟨0, .define 0 (.call "" endsFid #[] #[⟨0, ⟨.capabilityTarget 1, #[.field 0], tableTy⟩, false, none, none⟩])⟩] } })
      (r := capTargetRec)
      (a := ⟨[(1, .stateRef .storage)], [0], {}, [], 0, []⟩) = none := by
  decide +kernel

/-- `.deref` place base for an effect argument: refused. -/
theorem reject_effDeref :
    recv4CallOk [erasedCalleeRec]
      (b := withEffPlace recv4Body ⟨.deref 0, #[], tableTy⟩)
      (i := recv4Call (ops := [])) = none := by
  decide +kernel

end EffectArgs

end Fe.Link2.Reader
