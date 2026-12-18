import Fe.Sonatina.Link2.Call
import Fe.Sonatina.Link2.Slots

/-!
# Compositional State-Place Path Walk (`StorageMap` `.entry` + `.field` + `.index`)

Generalizes contract state-space (`.storage` / `.transient`) `load`, `store`, `borrow`, and `makeView`
statements to walk an arbitrary `List Step` path compositionally over a variable-length U instruction segment:
- `.field i` with `off = 0`: 0 U instructions
- `.field i` with `off > 0`: 1 U instruction (`u = add slot (imm 256 off)`)
- `.index idx` (stride 1): 1 U instruction (`u = add slot idxOp`)
- `.entry key` (`StorageMap` lookup, `codec = none`): 2 U instructions
  (`tmp = call %locate slot slot keyOp; u = extract_value tmp 0`)
- Final instruction:
  - `load`: `x = evm_sload/evm_tload slot`
  - `store`: `evm_sstore/evm_tstore slot valOp`
  - `borrow` / `makeView`: no final instruction (value is the final `slot` operand)
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HEnv HSection ExecFunc BOut FOut stepInst bindVals evalOp IRes)

/-! ## Non-reference classes & `ExecFunc` word fit -/

/-- A class whose related spec values are never `.ref _`, so `materialize` places them in a fresh cell
    when passed to a `view` parameter (such as `StorageMap::locate`'s key parameter). -/
def Class.nonRef : Class → Bool
  | .word _ _ | .str | .agg _ | .statePtr _ | .memWord | .dynString | .enum _ => true
  | _ => false

theorem ValRel.nonRef {G : W} {s : InterpState} {c : Class} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hnr : c.nonRef = true) (hr : ValRel G s c x h) : ∀ r, x ≠ .ref r := by
  intro r heq
  subst heq
  cases c <;> simp [Class.nonRef] at hnr
  all_goals cases h with
  | none => cases r <;> simp [ValRel] at hr
  | some v => cases r <;> cases v <;> simp [ValRel] at hr

/-- Any `.int 256 slot` argument accepted by `ExecFunc` satisfies `slot < 2 ^ 256`. -/
theorem execFunc_arg0_int256_lt {S : HSection} {I : ExecutionEnv} {g : String} {slot : Nat}
    {vs : List Fe.Sonatina.H.Val} {st : Fe.Sonatina.H.State} {o : FOut}
    (h : ExecFunc S I g (.int 256 slot :: vs) st o) : slot < 2 ^ 256 := by
  cases h with
  | mk _ _ hp _ =>
    unfold bindVals at hp
    split at hp
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
      rename_i f _ _ _ _ _
      cases hps : f.params with
      | nil => rw [hps] at hc; simp at hc
      | cons p0 ps =>
        rw [hps] at hc
        have hfit := hc.2 (p0, .int 256 slot) (by simp)
        rcases p0 with ⟨p0id, p0ty⟩
        cases p0ty <;> simp [Fe.Sonatina.H.Val.fitsIn] at hfit
        · obtain ⟨rfl, hlt⟩ := hfit; exact hlt
        · exact hfit
        · exact hfit
    · cases hp

/-! ## Compositional path checker -/

/-- One non-newtype, lane-free field step in state space `sp`: slot offset, pinned leaf space, and field type. -/
def stateFieldTy? (P : Program) (sp : AddressSpace) (ty : TypeId) (i : Nat) :
    Option (Nat × AddressSpace × TypeId) := do
  if !stateSpace sp then none
  let info ← P.types[ty]?
  let part ← (fieldTys info).bind (·[i]?)
  let p ← (info.storage.bind (·.fields)).bind (·[i]?)
  if (newtype? info).isNone ∧ (placementLane p).isNone then
    some (p.slot, pinnedSpace P part sp, part)
  else none

/-- One stride-1 array index step in state space `sp`: pinned element space and element type. -/
def stateIndexTy? (P : Program) (sp : AddressSpace) (ty : TypeId) : Option (AddressSpace × TypeId) := do
  if !stateSpace sp then none
  let info ← P.types[ty]?
  match info.kind with
  | .array elem _ =>
    let einfo ← P.types[elem]?
    let est ← einfo.storage
    if est.slots == 1 then some (pinnedSpace P elem sp, elem) else none
  | _ => none

/-- Whether `i1` is `u1 = add baseOp offOp` (in either operand order) with `u1 ∉ dU`. -/
def stateAddrAddDU? (dU : List Nat) (baseOp offOp : Fe.Sonatina.Operand) (i1 : HStmt) : Option Nat :=
  match i1.dsts, i1.inst with
  | [(u1, _)], .base (.bin .add a1 a2) =>
    if (opEq a1 baseOp && opEq a2 offOp || opEq a1 offOp && opEq a2 baseOp) = true ∧ u1 ∉ dU then
      some u1
    else none
  | _, _ => none

/-- The `core::ops::Location` aggregate class (`{u256, u256}`) returned by `StorageMap::locate`. -/
def locationClass : Class := .agg (.cons (.word 256 false) (.cons (.word 256 false) .nil))

/-- Check one `.entry key` step carried by `tmp = call %g slotOp slotOp keyOp; uSlot = extract_value tmp 0`. -/
def entryLocateStepOk (B : Budgets) (myBudget : Nat) (P : Program) (fns : List FnRec) (r : FnRec) (a : Abs)
    (sp : AddressSpace) (slotOp : Fe.Sonatina.Operand) (dU : List Nat) (spent : Nat)
    (entry : EntryLocate) (key : ValueId) (iCall iExt : HStmt) :
    Option (Nat × AddressSpace × List Nat × Nat) :=
  match iCall.dsts, iCall.inst, iExt.dsts, iExt.inst with
  | [(tmp, _)], .base (.call g [op0, op1, opKey]), [(uSlot, _)], .extractConst (.var tmp') 0 =>
    if tmp' == tmp && tmp ∉ dU && uSlot ∉ tmp :: dU then
      match recOf fns g, a.cls key with
      | some r', some keyCls =>
        let sp' := pinnedSpace P entry.entryTy (entry.space.getD sp)
        let bg := budgetOf B g
        match r'.params with
        | [⟨.param 0, .stateRef sp0⟩, ⟨.param 1, .word 256 false⟩, ⟨.param 2, keyParamCls⟩] =>
          let keyOk := keyParamCls == keyCls || (keyParamCls == .snap keyCls && keyCls.nonRef)
          if stateSpace sp && stateSpace sp' && sp0 == sp &&
              r'.func? == some entry.locate && r'.arity == 3 &&
              r'.ret == locationClass &&
              opEq op0 slotOp && opEq op1 slotOp &&
              valIs r key (some opKey) && keyOk &&
              decide (spent + bg ≤ myBudget) then
            some (uSlot, sp', uSlot :: tmp :: dU, spent + bg)
          else none
        | _ => none
      | _, _ => none
    else none
  | _, _, _, _ => none

/-- Walk `steps` against a prefix of `seg`, returning the leaf `(sp, ty, slotOp, dU, spent)` and leftover U insts. -/
def stateWalkStepsOk (B : Budgets) (myBudget : Nat) (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs) :
    AddressSpace → TypeId → Fe.Sonatina.Operand → List Nat → Nat → List Step → List HStmt →
    Option (AddressSpace × TypeId × Fe.Sonatina.Operand × List Nat × Nat × List HStmt)
  | sp, ty, slotOp, dU, spent, [], seg =>
    if stateSpace sp then some (sp, ty, slotOp, dU, spent, seg) else none
  | sp, ty, slotOp, dU, spent, .field i :: rest, seg =>
    match stateFieldTy? P sp ty i with
    | some (off, sp', fty) =>
      if off == 0 then
        stateWalkStepsOk B myBudget P fns b r a sp' fty slotOp dU spent rest seg
      else if off < 2 ^ 256 then
        match seg with
        | i1 :: seg' =>
          match stateAddrAddDU? dU slotOp (.imm 256 off) i1 with
          | some u1 => stateWalkStepsOk B myBudget P fns b r a sp' fty (.var u1) (u1 :: dU) spent rest seg'
          | none => none
        | [] => none
      else none
    | none => none
  | sp, ty, slotOp, dU, spent, .index idx :: rest, seg =>
    match stateIndexTy? P sp ty, indexOp? r a idx with
    | some (sp', ety), some idxOp =>
      match seg with
      | i1 :: seg' =>
        match stateAddrAddDU? dU slotOp idxOp i1 with
        | some u1 => stateWalkStepsOk B myBudget P fns b r a sp' ety (.var u1) (u1 :: dU) spent rest seg'
        | none => none
      | [] => none
    | _, _ => none
  | sp, ty, slotOp, dU, spent, .entry key :: rest, seg =>
    match b.entries.find? (·.collection == ty), seg with
    | some entry, iCall :: iExt :: seg' =>
      if entry.codec.isNone then
        match entryLocateStepOk B myBudget P fns r a sp slotOp dU spent entry key iCall iExt with
        | some (uSlot, sp', dU', spent') =>
          stateWalkStepsOk B myBudget P fns b r a sp' entry.entryTy (.var uSlot) dU' spent' rest seg'
        | none => none
      else none
    | _, _ => none
  | _, _, _, _, _, _ :: _, _ => none

/-- Final state-place action at the end of a compositional walk. -/
inductive WalkEnd where
  | load (v : ValueId) (sg : Bool) (placeTy : TypeId)
  | store (op : Operand) (vop : Fe.Sonatina.Operand) (placeTy : TypeId)
  | ref (v : ValueId) (isMut : Bool) (placeTy : TypeId)
  deriving Repr

/-- Check the final instruction(s) of a compositional state-place walk and build the post-statement `Abs`. -/
def stateWalkEndOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (end_ : WalkEnd)
    (sp : AddressSpace) (slotOp : Fe.Sonatina.Operand) (dU : List Nat) (spent : Nat) (rem : List HStmt) :
    Option Abs :=
  match end_, rem with
  | .load v sg _, [iLast] =>
    match iLast.dsts, iLast.inst with
    | [(x, .int 256)], .base (.evm eop [aop]) =>
      if (match sp, eop with | .storage, .sload => true | .transient, .tload => true | _, _ => false) &&
          opEq aop slotOp && decide (v < b.values.size) && decide (x ∉ dU) &&
          valIs r v (some (.var x)) then
        some { a with dN := (v, .word 256 sg) :: a.dN, dU := x :: dU, spent := spent }
      else none
    | _, _ => none
  | .store _ vop _, [iLast] =>
    match iLast.dsts, iLast.inst with
    | [], .base (.evm eop [aop, vop']) =>
      if (match sp, eop with | .storage, .sstore => true | .transient, .tstore => true | _, _ => false) &&
          opEq aop slotOp && opEq vop' vop then
        some { a with dU := dU, spent := spent }
      else none
    | _, _ => none
  | .ref v _ placeTy, [] =>
    if pinnedSpace P placeTy sp == sp && decide (v < b.values.size) && valIs r v (some slotOp) then
      some { a with dN := (v, .stateRef sp) :: a.dN, dU := dU, spent := spent }
    else none
  | _, _ => none

/-- Compositional state-place checker for `load`, `store`, `borrow`, and `makeView` on `.storage` / `.transient`
    places carried by one or more U instructions (`seg ≠ []`). -/
def statePathOk (B : Budgets) (myBudget : Nat) (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs)
    (st : Statement) (seg : List HStmt) : Option Abs :=
  if seg.isEmpty || !decide (a.spent ≤ myBudget) then none
  else
    match st.kind with
    | .define v (.load place _) =>
      match statePlaceBase? P b r a place, int256? P place.ty, valClass P b v with
      | some (sp, baseTy, baseOp), some sg, some (.word bits sg') =>
        if bits == 256 && sg == sg' then
          (stateWalkStepsOk B myBudget P fns b r a sp baseTy baseOp a.dU a.spent place.path.toList seg).bind
            fun (sp', _, slotOp, dU', spent', rem) =>
              stateWalkEndOk P b r a (.load v sg place.ty) sp' slotOp dU' spent' rem
        else none
      | _, _, _ => none
    | .store place op =>
      match statePlaceBase? P b r a place, int256? P place.ty, a.cls op.value, r.val op.value with
      | some (sp, baseTy, baseOp), some _, some (.word bits _), some vop =>
        if bits == 256 then
          (stateWalkStepsOk B myBudget P fns b r a sp baseTy baseOp a.dU a.spent place.path.toList seg).bind
            fun (sp', _, slotOp, dU', spent', rem) =>
              stateWalkEndOk P b r a (.store op vop place.ty) sp' slotOp dU' spent' rem
        else none
      | _, _, _, _ => none
    | .define v (.borrow place kind _) =>
      match statePlaceBase? P b r a place with
      | some (sp, baseTy, baseOp) =>
        (stateWalkStepsOk B myBudget P fns b r a sp baseTy baseOp a.dU a.spent place.path.toList seg).bind
          fun (sp', _, slotOp, dU', spent', rem) =>
            stateWalkEndOk P b r a (.ref v (kind == .mut) place.ty) sp' slotOp dU' spent' rem
      | none => none
    | .define v (.makeView place _) =>
      match statePlaceBase? P b r a place with
      | some (sp, baseTy, baseOp) =>
        (stateWalkStepsOk B myBudget P fns b r a sp baseTy baseOp a.dU a.spent place.path.toList seg).bind
          fun (sp', _, slotOp, dU', spent', rem) =>
            stateWalkEndOk P b r a (.ref v false place.ty) sp' slotOp dU' spent' rem
      | none => none
    | _ => none

/-! ## Spec step lemmas -/

private theorem stateSpace_pinned_ok {P : Program} {sp : AddressSpace} (ty : TypeId)
    (h : stateSpace sp = true) : stateSpace (pinnedSpace P ty sp) = true := by
  unfold pinnedSpace
  have hsp : sp = .storage ∨ sp = .transient := by cases sp <;> simp [stateSpace] at h ⊢
  rcases hsp with rfl | rfl <;> (
    cases hti : P.types[ty]? with
    | none => simp [stateSpace]
    | some info =>
      rcases info with ⟨_, _, _, _, pinned, _, _, _, _⟩
      cases pinned with
      | none => simp [stateSpace]
      | some p => cases p <;> simp [stateSpace])

private theorem stepInst_add_off {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {hs : Fe.Sonatina.H.State}
    {a1 a2 slotOp offOp : Fe.Sonatina.Operand} {a off : Nat}
    (ha : evalOp env slotOp = some (.int 256 a))
    (ho : evalOp env offOp = some (.int 256 off))
    (hord : (opEq a1 slotOp && opEq a2 offOp || opEq a1 offOp && opEq a2 slotOp) = true) :
    Fe.Sonatina.H.stepInst c I env hs (.base (.bin .add a1 a2)) = .ok [.int 256 ((a + off) % wordMod)] hs := by
  have hwrap : Fe.Sonatina.wrap 256 ((a : Int) + (off : Int)) = (a + off) % wordMod := by
    simp only [Fe.Sonatina.wrap, wordMod]
    have hnat : ((a : Int) + (off : Int)) = ((a + off : Nat) : Int) := by omega
    rw [hnat]
    exact_mod_cast (rfl : ((a + off) % 2 ^ 256) = ((a + off) % 2 ^ 256))
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hord
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [opEq_eq h1, opEq_eq h2]
    simp only [Fe.Sonatina.H.stepInst, ha, ho]
    simp [Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, hwrap]
  · rw [opEq_eq h1, opEq_eq h2]
    have hcomm : Fe.Sonatina.wrap 256 ((off : Int) + (a : Int)) = (a + off) % wordMod := by
      rw [Int.add_comm]; exact hwrap
    simp only [Fe.Sonatina.H.stepInst, ha, ho]
    simp [Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, hcomm]

private theorem stateFieldTy?_refStep {P : Program} {sp sp' : AddressSpace} {ty fty : TypeId} {i off : Nat}
    {fr : Frame} {slot : Nat} (h : stateFieldTy? P sp ty i = some (off, sp', fty)) :
    (sp = .storage ∨ sp = .transient) ∧ stateSpace sp' = true ∧
    (refStep P fr (.host sp slot none) ty (.field i) : InterpM Env World (Ref × TypeId)) =
      pure (.host sp' ((slot + off) % wordMod) none, fty) := by
  unfold stateFieldTy? at h
  split at h
  · cases h
  · next hsp =>
    have hspT : stateSpace sp = true := by cases h1 : stateSpace sp <;> simp_all
    have hspOr : sp = .storage ∨ sp = .transient := by cases sp <;> simp [stateSpace] at hspT ⊢
    cases hinfo : P.types[ty]? with
    | none => simp [hinfo] at h
    | some info =>
      rw [hinfo] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases hfts : fieldTys info with
      | none => simp [hfts] at h
      | some fts =>
        simp only [hfts, Option.bind_some] at h
        cases hfi : fts[i]? with
        | none => simp [hfi] at h
        | some part =>
          simp only [hfi, Option.bind_some] at h
          cases hst : info.storage with
          | none => simp [hst] at h
          | some st =>
            simp only [hst, Option.bind_some] at h
            cases hpls : st.fields with
            | none => simp [hpls] at h
            | some pls =>
              simp only [hpls, Option.bind_some] at h
              cases hpi : pls[i]? with
              | none => simp [hpi] at h
              | some p =>
                simp only [hpi, Option.bind_some] at h
                split at h
                · next hcond =>
                  cases h
                  obtain ⟨hnt, hlane⟩ := hcond
                  have hnt' : newtype? info = none := by cases h1 : newtype? info <;> simp_all
                  have hlane' : placementLane p = none := by cases h1 : placementLane p <;> simp_all
                  have hstTy : (stepTy P ty (.field i) : InterpM Env World TypeId) = pure fty :=
                    stepTy_field hinfo (by simp [hfts, hfi])
                  have hsp' : stateSpace (pinnedSpace P fty sp) = true := stateSpace_pinned_ok fty hspT
                  refine ⟨hspOr, hsp', ?_⟩
                  unfold refStep
                  rw [hstTy]
                  simp only [typeInfo, hinfo, expectSome_some, pure_bind]
                  rcases hspOr with rfl | rfl <;>
                    simp [hnt', hst, hpls, expectSome_some, hpi, hlane', pinRef]
                · cases h

private theorem stateIndexTy?_refStep {P : Program} {sp sp' : AddressSpace} {ty ety : TypeId}
    {fr : Frame} {idx : Index} {slot off : Nat}
    (h : stateIndexTy? P sp ty = some (sp', ety))
    (hidx : (indexNat fr idx : InterpM Env World Nat) = pure off) :
    (sp = .storage ∨ sp = .transient) ∧ stateSpace sp' = true ∧
    (refStep P fr (.host sp slot none) ty (.index idx) : InterpM Env World (Ref × TypeId)) =
      pure (.host sp' ((slot + off) % wordMod) none, ety) := by
  unfold stateIndexTy? at h
  split at h
  · cases h
  · next hsp =>
    have hspT : stateSpace sp = true := by cases h1 : stateSpace sp <;> simp_all
    have hspOr : sp = .storage ∨ sp = .transient := by cases sp <;> simp [stateSpace] at hspT ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨info, hinfo, hrest⟩ := h
    cases hk : info.kind <;> rw [hk] at hrest
    all_goals try cases hrest
    case array elem len =>
      simp only [Option.bind_eq_some_iff] at hrest
      obtain ⟨einfo, heinfo, est, hest, hst1⟩ := hrest
      split at hst1
      · next h1 =>
        cases hst1
        simp only [beq_iff_eq] at h1
        have hstTy : (stepTy P ty (.index idx) : InterpM Env World TypeId) = pure ety :=
          stepTy_index hinfo hk
        have hsp' : stateSpace (pinnedSpace P ety sp) = true := stateSpace_pinned_ok ety hspT
        refine ⟨hspOr, hsp', ?_⟩
        unfold refStep
        rw [hstTy]
        simp only [typeInfo, hinfo, expectSome_some, pure_bind]
        rcases hspOr with rfl | rfl <;>
          simp [hidx, heinfo, hest, h1, expectSome_some, pinRef]
      · cases hst1

private theorem walkPlain_trans_step {P : Program} {fr : Frame} {r0 r1 r2 : Ref}
    {ty0 ty1 ty2 : TypeId} {step : Step} {rest tail : List Step}
    (hstep : ∀ k, step ≠ .entry k)
    (href : (refStep P fr r0 ty0 step : InterpM Env World (Ref × TypeId)) = pure (r1, ty1))
    (hrest : (walkPlain P fr r1 ty1 rest : InterpM Env World (Ref × TypeId × List Step)) = pure (r2, ty2, tail)) :
    (walkPlain P fr r0 ty0 (step :: rest) : InterpM Env World (Ref × TypeId × List Step)) = pure (r2, ty2, tail) := by
  cases step with
  | entry k => exact absurd rfl (hstep k)
  | field _ | variantField _ _ | index _ =>
    simp only [walkPlain, href, pure_bind, hrest]

private theorem add_mod_eq {a b c : Nat} (h : a = b ∨ a = b % wordMod) :
    (a + c) % wordMod = (b + c) % wordMod := by
  rcases h with rfl | rfl
  · rfl
  · simp [Nat.add_mod]

private theorem uint256_ofNat_eq_of_mod {a b : Nat} (h : a = b ∨ a = b % wordMod) :
    UInt256.ofNat a = UInt256.ofNat b := by
  rcases h with rfl | rfl
  · rfl
  · unfold UInt256.ofNat
    apply congrArg UInt256.mk
    apply Fin.ext
    simp [Fin.ofNat, UInt256.size, wordMod]

/-- Skip leading zero-offset `.field` steps so the next step consumes U instructions or reaches `[]`. -/
def skipZeroFields (P : Program) : AddressSpace → TypeId → List Step → AddressSpace × TypeId × List Step
  | sp, ty, .field i :: rest =>
    match stateFieldTy? P sp ty i with
    | some (0, sp', fty) => skipZeroFields P sp' fty rest
    | _ => (sp, ty, .field i :: rest)
  | sp, ty, steps => (sp, ty, steps)

private theorem skipZeroFields_sound {P : Program} {fr : Frame} {sp sp' : AddressSpace} {ty ty' : TypeId}
    {specSlot curSlot : Nat} {steps steps' : List Step}
    (hskip : skipZeroFields P sp ty steps = (sp', ty', steps'))
    (hmod : specSlot = curSlot ∨ specSlot = curSlot % wordMod) :
    ∃ specSlot', (specSlot' = curSlot ∨ specSlot' = curSlot % wordMod) ∧
      ∀ rEnd tyEnd tail,
        (walkPlain P fr (.host sp' specSlot' none) ty' steps' : InterpM Env World _) = pure (rEnd, tyEnd, tail) →
        (walkPlain P fr (.host sp specSlot none) ty steps : InterpM Env World _) = pure (rEnd, tyEnd, tail) := by
  induction steps generalizing sp ty specSlot with
  | nil =>
    simp only [skipZeroFields, Prod.mk.injEq] at hskip
    obtain ⟨rfl, rfl, rfl⟩ := hskip
    exact ⟨specSlot, hmod, fun _ _ _ h => h⟩
  | cons s rest ih =>
    cases s with
    | field i =>
      unfold skipZeroFields at hskip
      cases hf : stateFieldTy? P sp ty i with
      | none =>
        rw [hf] at hskip; simp only [Prod.mk.injEq] at hskip
        obtain ⟨rfl, rfl, rfl⟩ := hskip
        exact ⟨specSlot, hmod, fun _ _ _ h => h⟩
      | some triple =>
        rcases triple with ⟨off, sp1, fty⟩
        rw [hf] at hskip
        cases off with
        | zero =>
          obtain ⟨_, _, href⟩ := stateFieldTy?_refStep (fr := fr) (slot := specSlot) hf
          have hmod1 : (specSlot + 0) % wordMod = curSlot % wordMod := by
            rw [Nat.add_zero]
            rcases hmod with rfl | rfl
            · rfl
            · exact Nat.mod_mod curSlot wordMod
          obtain ⟨specSlot', hmod', hwalk'⟩ := ih hskip (.inr hmod1)
          exact ⟨specSlot', hmod', fun rEnd tyEnd tail hw =>
            walkPlain_trans_step (fun _ h => by cases h) href (hwalk' rEnd tyEnd tail hw)⟩
        | succ _ =>
          simp only [Prod.mk.injEq] at hskip
          obtain ⟨rfl, rfl, rfl⟩ := hskip
          exact ⟨specSlot, hmod, fun _ _ _ h => h⟩
    | variantField _ _ | index _ | entry _ =>
      simp only [skipZeroFields, Prod.mk.injEq] at hskip
      obtain ⟨rfl, rfl, rfl⟩ := hskip
      exact ⟨specSlot, hmod, fun _ _ _ h => h⟩

private theorem skipZeroFields_stepsOk {B : Budgets} {myBudget : Nat} {P : Program} {fns : List FnRec}
    {b : Body} {r : FnRec} {a : Abs} {sp sp' : AddressSpace} {ty ty' : TypeId}
    {slotOp : Fe.Sonatina.Operand} {dU : List Nat} {spent : Nat}
    {steps steps' : List Step} {seg : List HStmt}
    (hskip : skipZeroFields P sp ty steps = (sp', ty', steps')) :
    stateWalkStepsOk B myBudget P fns b r a sp ty slotOp dU spent steps seg =
      stateWalkStepsOk B myBudget P fns b r a sp' ty' slotOp dU spent steps' seg := by
  induction steps generalizing sp ty with
  | nil =>
    simp only [skipZeroFields, Prod.mk.injEq] at hskip
    obtain ⟨rfl, rfl, rfl⟩ := hskip; rfl
  | cons s rest ih =>
    cases s with
    | field i =>
      unfold skipZeroFields at hskip
      cases hf : stateFieldTy? P sp ty i with
      | none =>
        rw [hf] at hskip; simp only [Prod.mk.injEq] at hskip
        obtain ⟨rfl, rfl, rfl⟩ := hskip; rfl
      | some triple =>
        rcases triple with ⟨off, sp1, fty⟩
        rw [hf] at hskip
        cases off with
        | zero =>
          simp only [stateWalkStepsOk, hf, beq_self_eq_true, ↓reduceIte]
          exact ih hskip
        | succ _ =>
          simp only [Prod.mk.injEq] at hskip
          obtain ⟨rfl, rfl, rfl⟩ := hskip; rfl
    | variantField _ _ | index _ | entry _ =>
      simp only [skipZeroFields, Prod.mk.injEq] at hskip
      obtain ⟨rfl, rfl, rfl⟩ := hskip; rfl

private theorem skipZeroFields_noZero {P : Program} {sp sp' : AddressSpace} {ty ty' : TypeId}
    {steps steps' : List Step} (hskip : skipZeroFields P sp ty steps = (sp', ty', steps')) :
    ∀ i rest, steps' = .field i :: rest → ∀ sp1 fty, stateFieldTy? P sp' ty' i ≠ some (0, sp1, fty) := by
  induction steps generalizing sp ty with
  | nil =>
    simp only [skipZeroFields, Prod.mk.injEq] at hskip
    obtain ⟨_, _, h⟩ := hskip; subst h; intro _ _ h; cases h
  | cons s rest ih =>
    cases s with
    | field i =>
      unfold skipZeroFields at hskip
      cases hf : stateFieldTy? P sp ty i with
      | none =>
        rw [hf] at hskip; simp only [Prod.mk.injEq] at hskip
        obtain ⟨rfl, rfl, rfl⟩ := hskip
        intro i' _ h _ _ h2; cases h; rw [hf] at h2; cases h2
      | some triple =>
        rcases triple with ⟨off, sp1, fty⟩
        rw [hf] at hskip
        cases off with
        | zero => exact ih hskip
        | succ _ =>
          simp only [Prod.mk.injEq] at hskip
          obtain ⟨rfl, rfl, rfl⟩ := hskip
          intro i' _ h _ _ h2; cases h; rw [hf] at h2; cases h2
    | variantField _ _ | index _ | entry _ =>
      simp only [skipZeroFields, Prod.mk.injEq] at hskip
      obtain ⟨_, _, h⟩ := hskip; subst h; intro _ _ h; cases h

/-! ## `HeadStateWalk` and its soundness -/

/-- Phase of a compositional state-place walk mid-statement. -/
inductive WalkPhase where
  | walking (curSp : AddressSpace) (curTy : TypeId) (slotOp : Fe.Sonatina.Operand) (remPath : List Step)
  | afterLocate (tmp : Nat) (nextSp : AddressSpace) (nextTy : TypeId) (remPath : List Step)
  deriving Repr

/-- Mid-statement state carried by `BodyHead.stateWalk` in `BodySim.lean`. -/
structure HeadStateWalk where
  B : Budgets
  myBudget : Nat
  st : Statement
  a : Abs
  a' : Abs
  end_ : WalkEnd
  phase : WalkPhase
  dU : List Nat
  spent : Nat
  remInsts : List HStmt

/-- The spec `Then` action corresponding to `WalkEnd` in frame `fr0`. -/
def WalkEnd.specThen (fr0 : Frame) : WalkEnd → Option Then
  | .load v _ placeTy => some (.load v placeTy)
  | .store op _ placeTy => (fr0.env[op.value]?.bind id).map (.store placeTy)
  | .ref v isMut placeTy => some (.borrow v placeTy isMut)

/-- Validity invariant of a `HeadStateWalk` at frame `fr` (`fr.work = [.walk ...]`), environment `env`,
    ghost world `G`, spec state `s`, and `fns`. -/
def HeadStateWalk.Valid (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) (blk : Block)
    (G : W) (s : InterpState) (base : Nat) (fr : Frame) (env : HEnv) (sw : HeadStateWalk) : Prop :=
  let fr0 := { fr with work := [] }
  sw.remInsts ≠ [] ∧
  (∀ k ∈ sw.a.dU, k ∈ sw.dU) ∧
  sw.spent ≤ sw.myBudget ∧
  G.spent ≤ sw.spent ∧
  Inv G s base P b r fr0 env { sw.a with dU := sw.dU, spent := sw.spent } ∧
  AtStmt fr0 blk sw.st ∧
  (match sw.end_ with
   | .load _ sg placeTy => int256? P placeTy = some sg
   | .store op vop placeTy => (int256? P placeTy).isSome ∧ (∃ sg', sw.a.cls op.value = some (.word 256 sg')) ∧ r.val op.value = some vop
   | .ref _ _ _ => True) ∧
  ∃ then_, sw.end_.specThen fr0 = some then_ ∧
    match sw.phase with
    | .walking curSp curTy slotOp remPath =>
      (∃ sp0 slot0 ty0 path0,
        fr.work = [.walk (.host sp0 slot0 none) ty0 path0 then_] ∧
        ∃ specSlot curSlot, evalOp env slotOp = some (.int 256 curSlot) ∧
          (specSlot = curSlot ∨ specSlot = curSlot % wordMod) ∧
          (∀ rEnd tyEnd tail,
            (walkPlain P fr (.host curSp specSlot none) curTy remPath : InterpM Env World _) = pure (rEnd, tyEnd, tail) →
            (walkPlain P fr (.host sp0 slot0 none) ty0 path0 : InterpM Env World _) = pure (rEnd, tyEnd, tail)) ∧
          (∀ k, slotOp = .var k → k ∈ sw.dU) ∧
          (∃ spL tyL slotL dUL spentL remL,
            stateWalkStepsOk sw.B sw.myBudget P fns b r sw.a curSp curTy slotOp sw.dU sw.spent remPath sw.remInsts =
              some (spL, tyL, slotL, dUL, spentL, remL) ∧
            stateWalkEndOk P b r sw.a sw.end_ spL slotL dUL spentL remL = some sw.a'))
    | .afterLocate tmp nextSp nextTy remPath =>
      ∃ at_ off_,
        fr.work = [.walk (.host nextSp at_ none) nextTy remPath then_] ∧
        at_ < 2 ^ 256 ∧
        env[tmp]? = some (.agg [.int 256 at_, .int 256 off_]) ∧
        tmp ∈ sw.dU ∧
        ∃ uSlot uTy iExt restInsts,
          sw.remInsts = iExt :: restInsts ∧
          iExt.dsts = [(uSlot, uTy)] ∧ iExt.inst = .extractConst (.var tmp) 0 ∧
          uSlot ∉ sw.dU ∧
          (∃ spL tyL slotL dUL spentL remL,
            stateWalkStepsOk sw.B sw.myBudget P fns b r sw.a nextSp nextTy (.var uSlot) (uSlot :: sw.dU) sw.spent remPath restInsts =
              some (spL, tyL, slotL, dUL, spentL, remL) ∧
            stateWalkEndOk P b r sw.a sw.end_ spL slotL dUL spentL remL = some sw.a')

/-- Outcome of executing one H instruction of a `HeadStateWalk`. -/
inductive WalkStepRes (B : Budgets) (myBudget : Nat) (P : Program) (host : Fe.Host.Host Env World)
    (I : ExecutionEnv) (fns : List FnRec)
    (base : Nat) (b : Body) (r : FnRec) (blk : Block) (rest : List Frame)
    (G : W) (s : InterpState) (w : World) (fr : Frame) (a' : Abs) (restInsts : List HStmt) : BOut → Prop where
  | contWalk {G' : W} {s' : InterpState} {w' : World} {fr' : Frame} {env' : HEnv} {hs' : Fe.Sonatina.H.State}
      {sw' : HeadStateWalk}
      (hG : G ≤ G') (hk : CellsKeep base s s' G G')
      (hsteps : Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w')
      (hblk : fr'.block = fr.block) (hstmt : fr'.stmt = fr.stmt)
      (hB : sw'.B = B) (hmy : sw'.myBudget = myBudget)
      (hrest : sw'.remInsts = restInsts) (ha' : sw'.a' = a')
      (hval : sw'.Valid P fns b r blk G' s' base fr' env') (hrel' : StRel G' s' w' hs') :
      WalkStepRes B myBudget P host I fns base b r blk rest G s w fr a' restInsts (.cont env' hs')
  | done {o : BOut} (hrem : restInsts = [])
      (hsim : Sim P host I base b r rest G s w fr a' 1 o) :
      WalkStepRes B myBudget P host I fns base b r blk rest G s w fr a' restInsts o

private theorem inv_insert_fresh {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {a : Abs} {u : Nat} {val : Fe.Sonatina.H.Val}
    (hinv : Inv G s base P b r fr env a) (hu : u ∉ a.dU) :
    Inv G s base P b r fr (env.insert u val) { a with dU := u :: a.dU } := by
  have hag : ∀ k ∈ a.dU, (env.insert u val)[k]? = env[k]? := fun k hk => insert_ne (fun h => hu (h ▸ hk))
  refine ⟨hinv.work, hinv.pending, hinv.borrows, hinv.sessions,
    fun v c hv => (hinv.vals v c hv).imp fun _ hx =>
      ⟨hx.1, by rw [bind_evalOp_agree (hinv.rho v c hv) hag]; exact hx.2⟩,
    fun v c hv k hk => List.mem_cons_of_mem _ (hinv.rho v c hv k hk),
    hinv.roots.agree fun j hj => hag j (hinv.varsIn j hj),
    fun j hj => List.mem_cons_of_mem _ (hinv.varsIn j hj),
    hinv.body, hinv.flags, hinv.envSize, hinv.baseLe,
    fun k off len hw => let ⟨hk', hwr⟩ := hinv.written k off len hw
      ⟨List.mem_cons_of_mem _ hk', fun blk o he => hwr blk o (by rwa [← hag k hk'])⟩,
    hinv.spent, hinv.extIn, hinv.extSnaps,
    fun u k ht => let ⟨hu, tb, hs', he⟩ := hinv.tags u k ht; ⟨List.mem_cons_of_mem _ hu, tb, hs', by rwa [hag u hu]⟩⟩

private theorem statePlaceBase?_in_dU {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {a : Abs} {place : IR.Place} {sp : AddressSpace} {baseTy : TypeId}
    {baseOp : Fe.Sonatina.Operand}
    (hinv : Inv G s base P b r fr env a) (h : statePlaceBase? P b r a place = some (sp, baseTy, baseOp)) :
    ∀ k, baseOp = .var k → k ∈ a.dU := by
  rcases statePlaceBase?_some h with ⟨k', p, info, _, hr, _, _, _, _, rfl⟩ |
      ⟨c, sp₀, T, _, hcls, hvc, _, _, _⟩
  · intro k hk; cases hk; exact hinv.varsIn p (param_mem_rootVars hr)
  · intro k hk; subst hk; exact hinv.rho c (.stateRef sp₀) hcls k hvc

/-- Start a compositional state-place walk from `statePathOk`: takes 1 spec `execStatement` step into
    `frWalk.work = [.walk ...]` and builds `HeadStateWalk.Valid`. -/
theorem statePath_start {B : Budgets} {myBudget : Nat} {P : Program} {fns : List FnRec} {b : Body} {r : FnRec}
    {blk : Block} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {G : W} {s : InterpState} {w : World} {base : Nat} {fr : Frame} {env : HEnv} {rest : List Frame}
    {a a' : Abs} {st : Statement} {seg : List HStmt}
    (hok : statePathOk B myBudget P fns b r a st seg = some a')
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st) :
    ∃ (frWalk : Frame) (sw : HeadStateWalk),
      Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨frWalk :: rest⟩ s w ∧
      frWalk.block = fr.block ∧ frWalk.stmt = fr.stmt ∧
      sw.B = B ∧ sw.myBudget = myBudget ∧ sw.remInsts = seg ∧ sw.a' = a' ∧
      sw.Valid P fns b r blk G s base frWalk env := by
  unfold statePathOk at hok
  split at hok
  · cases hok
  · next hne =>
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not] at hne
    have hseg_ne : seg ≠ [] := by intro h; simp [h] at hne
    have hbud : a.spent ≤ myBudget := hne.2
    have hfr0 : ∀ wk, ({ ({ fr with work := wk } : Frame) with work := [] } : Frame) = fr := by
      intro wk; have hw := hinv.work; cases fr; dsimp only at hw ⊢; rw [hw]
    obtain ⟨sid, skind⟩ := st
    cases skind with
    | define v expr =>
      cases expr with
      | load place mode =>
        simp only at hok
        cases hpb : statePlaceBase? P b r a place <;> rw [hpb] at hok <;> try cases hok
        case some pb =>
          rcases pb with ⟨sp, baseTy, baseOp⟩
          cases hi256 : int256? P place.ty <;> rw [hi256] at hok <;> try cases hok
          case some sg =>
            cases hvc : valClass P b v <;> rw [hvc] at hok <;> try cases hok
            case some vc =>
              cases vc <;> try cases hok
              case word bits sg' =>
                dsimp only at hok
                by_cases hcond : (bits == 256 && sg == sg') = true
                · simp only [hcond, ↓reduceIte] at hok
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  obtain ⟨rfl, rfl⟩ := hcond
                  simp only [Option.bind_eq_some_iff] at hok
                  obtain ⟨⟨spL, tyL, slotL, dUL, spentL, remL⟩, hwalk, hend⟩ := hok
                  obtain ⟨ad, hbase, hev⟩ := statePlaceBase?_inv hinv hpb
                  let frWalk : Frame := { fr with work := [.walk (.host sp ad none) baseTy place.path.toList (.load v place.ty)] }
                  let sw : HeadStateWalk := ⟨B, myBudget, ⟨sid, .define v (.load place mode)⟩, a, a',
                    .load v sg place.ty, .walking sp baseTy baseOp place.path.toList, a.dU, a.spent, seg⟩
                  refine ⟨frWalk, sw, .single ?_, rfl, rfl, rfl, rfl, rfl, rfl,
                    hseg_ne, fun _ h => h, hbud, hinv.spent, by rw [hfr0]; exact hinv, by rw [hfr0]; exact hat,
                    hi256, .load v place.ty, rfl, sp, ad, baseTy, place.path.toList, rfl, ad, ad, hev, .inl rfl,
                    fun _ _ _ h => h, statePlaceBase?_in_dU hinv hpb,
                    spL, tyL, slotL, dUL, spentL, remL, hwalk, hend⟩
                  unfold StepTo; rw [step_atStmt P _ hat]; simp only [execStatement, statementWork, hbase, pure_bind]; rfl
                · simp [hcond] at hok
      | borrow place kind prov =>
        simp only at hok
        cases hpb : statePlaceBase? P b r a place <;> rw [hpb] at hok <;> try cases hok
        case some pb =>
          rcases pb with ⟨sp, baseTy, baseOp⟩
          simp only [Option.bind_eq_some_iff] at hok
          obtain ⟨⟨spL, tyL, slotL, dUL, spentL, remL⟩, hwalk, hend⟩ := hok
          obtain ⟨ad, hbase, hev⟩ := statePlaceBase?_inv hinv hpb
          let frWalk : Frame := { fr with work := [.walk (.host sp ad none) baseTy place.path.toList (.borrow v place.ty (kind == .mut))] }
          let sw : HeadStateWalk := ⟨B, myBudget, ⟨sid, .define v (.borrow place kind prov)⟩, a, a',
            .ref v (kind == .mut) place.ty, .walking sp baseTy baseOp place.path.toList, a.dU, a.spent, seg⟩
          refine ⟨frWalk, sw, .single ?_, rfl, rfl, rfl, rfl, rfl, rfl,
            hseg_ne, fun _ h => h, hbud, hinv.spent, by rw [hfr0]; exact hinv, by rw [hfr0]; exact hat,
            trivial, .borrow v place.ty (kind == .mut), rfl, sp, ad, baseTy, place.path.toList, rfl, ad, ad, hev, .inl rfl,
            fun _ _ _ h => h, statePlaceBase?_in_dU hinv hpb,
            spL, tyL, slotL, dUL, spentL, remL, hwalk, hend⟩
          unfold StepTo; rw [step_atStmt P _ hat]; simp only [execStatement, statementWork, hbase, pure_bind]; rfl
      | makeView place acc =>
        simp only at hok
        cases hpb : statePlaceBase? P b r a place <;> rw [hpb] at hok <;> try cases hok
        case some pb =>
          rcases pb with ⟨sp, baseTy, baseOp⟩
          simp only [Option.bind_eq_some_iff] at hok
          obtain ⟨⟨spL, tyL, slotL, dUL, spentL, remL⟩, hwalk, hend⟩ := hok
          obtain ⟨ad, hbase, hev⟩ := statePlaceBase?_inv hinv hpb
          let frWalk : Frame := { fr with work := [.walk (.host sp ad none) baseTy place.path.toList (.borrow v place.ty false)] }
          let sw : HeadStateWalk := ⟨B, myBudget, ⟨sid, .define v (.makeView place acc)⟩, a, a',
            .ref v false place.ty, .walking sp baseTy baseOp place.path.toList, a.dU, a.spent, seg⟩
          refine ⟨frWalk, sw, .single ?_, rfl, rfl, rfl, rfl, rfl, rfl,
            hseg_ne, fun _ h => h, hbud, hinv.spent, by rw [hfr0]; exact hinv, by rw [hfr0]; exact hat,
            trivial, .borrow v place.ty false, rfl, sp, ad, baseTy, place.path.toList, rfl, ad, ad, hev, .inl rfl,
            fun _ _ _ h => h, statePlaceBase?_in_dU hinv hpb,
            spL, tyL, slotL, dUL, spentL, remL, hwalk, hend⟩
          unfold StepTo; rw [step_atStmt P _ hat]; simp only [execStatement, statementWork, hbase, pure_bind]; rfl
      | _ => simp at hok
    | store place op =>
      simp only at hok
      cases hpb : statePlaceBase? P b r a place <;> rw [hpb] at hok <;> try cases hok
      case some pb =>
        rcases pb with ⟨sp, baseTy, baseOp⟩
        cases hi256 : int256? P place.ty <;> rw [hi256] at hok <;> try cases hok
        case some sg =>
          cases hcl : a.cls op.value <;> rw [hcl] at hok <;> try cases hok
          case some vc =>
            cases vc <;> try cases hok
            case word bits sg' =>
              cases hrv : r.val op.value <;> rw [hrv] at hok <;> try cases hok
              case some vop =>
                dsimp only at hok
                by_cases h256 : (bits == 256) = true
                · simp only [h256, ↓reduceIte] at hok
                  have hb256 : bits = 256 := beq_iff_eq.mp h256
                  subst hb256
                  simp only [Option.bind_eq_some_iff] at hok
                  obtain ⟨⟨spL, tyL, slotL, dUL, spentL, remL⟩, hwalk, hend⟩ := hok
                  obtain ⟨ad, hbase, hev⟩ := statePlaceBase?_inv hinv hpb
                  obtain ⟨xv, hxv, _⟩ := hinv.vals op.value (.word 256 sg') hcl
                  let frWalk : Frame := { fr with work := [.walk (.host sp ad none) baseTy place.path.toList (.store place.ty xv)] }
                  let sw : HeadStateWalk := ⟨B, myBudget, ⟨sid, .store place op⟩, a, a',
                    .store op vop place.ty, .walking sp baseTy baseOp place.path.toList, a.dU, a.spent, seg⟩
                  refine ⟨frWalk, sw, .single ?_, rfl, rfl, rfl, rfl, rfl, rfl,
                    hseg_ne, fun _ h => h, hbud, hinv.spent, by rw [hfr0]; exact hinv, by rw [hfr0]; exact hat,
                    ⟨by simp [hi256], ⟨sg', hcl⟩, hrv⟩, .store place.ty xv, by simp [WalkEnd.specThen, sw, frWalk, hxv],
                    sp, ad, baseTy, place.path.toList, rfl, ad, ad, hev, .inl rfl,
                    fun _ _ _ h => h, statePlaceBase?_in_dU hinv hpb,
                    spL, tyL, slotL, dUL, spentL, remL, hwalk, hend⟩
                  unfold StepTo; rw [step_atStmt P _ hat]
                  simp only [execStatement, statementWork, Frame.value, hxv, hbase, pure_bind]; rfl
                · simp [h256] at hok
    | _ => simp at hok

/-- Helper: finish a `.ref v isMut placeTy` walk when `restInsts = []` and `evalOp env' (.var u) = some (.int 256 slot)`
    with `slot < wordMod`. -/
private theorem walk_finish_ref {P : Program} {fns : List FnRec} {b : Body} {r : FnRec} {blk : Block}
    {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {G : W} {s : InterpState} {w : World} {base : Nat} {fr : Frame} {env : HEnv} {rest : List Frame}
    {a a' : Abs} {dU : List Nat} {spent myBudget : Nat} {B : Budgets}
    {v : ValueId} {isMut : Bool} {placeTy ty0 curTy : TypeId}
    {sp0' curSp spL : AddressSpace} {slot0 specSlot curSlot : Nat} {slotOp slotL : Fe.Sonatina.Operand}
    {path0 remPath : List Step} {tyL : TypeId} {dUL : List Nat} {spentL : Nat} {remL : List HStmt}
    (hinv : Inv G s base P b r { fr with work := [] } env { a with dU := dU, spent := spent })
    (hat : AtStmt { fr with work := [] } blk st)
    (hwork : fr.work = [.walk (.host sp0' slot0 none) ty0 path0 (.borrow v placeTy isMut)])
    (hev : evalOp env slotOp = some (.int 256 curSlot))
    (hcurLt : curSlot < wordMod)
    (hmod : specSlot = curSlot ∨ specSlot = curSlot % wordMod)
    (hwalkPre : ∀ rEnd tyEnd tail,
      (walkPlain P fr (.host curSp specSlot none) curTy remPath : InterpM Env World _) = pure (rEnd, tyEnd, tail) →
      (walkPlain P fr (.host sp0' slot0 none) ty0 path0 : InterpM Env World _) = pure (rEnd, tyEnd, tail))
    (hinDU : ∀ k, slotOp = .var k → k ∈ dU)
    (hsteps : stateWalkStepsOk B myBudget P fns b r a curSp curTy slotOp dU spent remPath [] =
      some (spL, tyL, slotL, dUL, spentL, remL))
    (hend : stateWalkEndOk P b r a (.ref v isMut placeTy) spL slotL dUL spentL remL = some a')
    (hrel : StRel G s w hs) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 (.cont env hs) := by
  have hskipEq : ∃ sp1 ty1 rem1, skipZeroFields P curSp curTy remPath = (sp1, ty1, rem1) := ⟨_, _, _, rfl⟩
  obtain ⟨sp1, ty1, rem1, hskip⟩ := hskipEq
  rw [skipZeroFields_stepsOk hskip] at hsteps
  obtain ⟨specSlot1, hmod1, hwalk1⟩ := skipZeroFields_sound (fr := fr) hskip hmod
  cases rem1 with
  | cons s0 rs =>
    exfalso
    cases s0 with
    | field i =>
      unfold stateWalkStepsOk at hsteps
      cases hf : stateFieldTy? P sp1 ty1 i <;> rw [hf] at hsteps <;> try cases hsteps
      case some tr =>
        rcases tr with ⟨off, sp2, fty⟩
        cases off with
        | zero => exact skipZeroFields_noZero hskip i rs rfl sp2 fty hf
        | succ _ => simp at hsteps
    | index idx =>
      unfold stateWalkStepsOk at hsteps
      cases hix : stateIndexTy? P sp1 ty1 <;> rw [hix] at hsteps <;> simp at hsteps
      cases hop : indexOp? r a idx <;> rw [hop] at hsteps <;> simp at hsteps
    | entry key =>
      simp [stateWalkStepsOk] at hsteps
    | variantField _ _ => simp [stateWalkStepsOk] at hsteps
  | nil =>
    unfold stateWalkStepsOk at hsteps
    split at hsteps
    · next hsp1 =>
      cases hsteps
      unfold stateWalkEndOk at hend
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hend
      split at hend <;> try cases hend
      next hc =>
        obtain ⟨⟨hpin, hv⟩, hvis⟩ := hc
        have hspecEq : specSlot1 = curSlot := by
          rcases hmod1 with h1 | h2
          · exact h1
          · rw [h2, Nat.mod_eq_of_lt hcurLt]
        have hwalkFull : (walkPlain P fr (.host sp0' slot0 none) ty0 path0 : InterpM Env World _) =
            pure (.host spL curSlot none, tyL, []) :=
          hwalkPre _ _ _ (hwalk1 _ _ _ (by simp [walkPlain, hspecEq]))
        have hstep1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
            ⟨{ fr with work := [.define v (.ref (.host spL curSlot none))] } :: rest⟩ s w := by
          unfold StepTo
          simp only [Sem.step, hat.block, expectSome_some, pure_bind, hwork, stepWork, hwalkFull, afterPlace,
            packedLane?, Bool.and_false, wholeRef]
          rfl
        have hstep2 : StepTo P (specHost regionLen creations) I
            ⟨{ fr with work := [.define v (.ref (.host spL curSlot none))] } :: rest⟩ s w
            ⟨({ fr with work := [] }.setVal v (.ref (.host spL curSlot none))).succ :: rest⟩ s w :=
          stepTo_define P _ I (fr := { fr with work := [.define v (.ref (.host spL curSlot none))] })
            hat.flags hat.block hat.stmt rfl (hinv.envSize ▸ hv)
        refine ⟨G, s, w, ({ fr with work := [] }.setVal v (.ref (.host spL curSlot none))).succ,
          W.le_refl G, CellsKeep.refl base s G, .step hstep1 (.single hstep2), rfl, rfl, ?_, hrel⟩
        refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv ?_ (fun k hk => by rw [valIs_eq hvis] at hk; exact hinDU k (Option.some.inj hk))
        rw [valIs_eq hvis, Option.bind_some, hev]
        exact ⟨rfl, rfl, rfl, rfl⟩
    · cases hsteps

/-- Execute a non-call H instruction (`InstRun`) of a `HeadStateWalk`! -/
theorem HeadStateWalk.stepInst {S : HSection} {P : Program} {fns : List FnRec} {b : Body} {r : FnRec} {blk : Block}
    {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {G : W} {s : InterpState} {w : World} {base : Nat} {fr : Frame} {env : HEnv} {rest : List Frame}
    {hs : Fe.Sonatina.H.State} {sw : HeadStateWalk} {i : HStmt} {restInsts : List HStmt} {o : BOut}
    (hrem : sw.remInsts = i :: restInsts)
    (hval : sw.Valid P fns b r blk G s base fr env)
    (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) :
    WalkStepRes sw.B sw.myBudget P (specHost regionLen creations) I fns base b r blk rest G s w fr sw.a' restInsts o := by
  obtain ⟨_, hsub, hbud, hspG, hinv, hat, hendInfo, then_, hthen, hph⟩ := hval
  cases hphk : sw.phase with
  | afterLocate tmp nextSp nextTy remPath =>
    rw [hphk] at hph
    obtain ⟨at_, off_, hwork, hatLt, htmp, htmpDU, uSlot, uTy, iExt, restInsts', hrem', hdsts, hinst, huFresh,
      spL, tyL, slotL, dUL, spentL, remL, hwalk, hend⟩ := hph
    rw [hrem] at hrem'; cases hrem'
    cases hrun with
    | alloca hi => rw [hinst] at hi; cases hi
    | objAlloc hi => rw [hinst] at hi; cases hi
    | malloc hi => rw [hinst] at hi; cases hi
    | exhausted hi => rw [hinst] at hi; cases hi
    | exit hi => rw [hinst] at hi; simp [Fe.Sonatina.H.stepInst, evalOp, htmp] at hi
    | ub hi => rw [hinst] at hi; simp [Fe.Sonatina.H.stepInst, evalOp, htmp] at hi
    | step hi hbv =>
      rw [hinst] at hi
      simp only [Fe.Sonatina.H.stepInst, evalOp, htmp, List.getElem?_cons_zero, IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [hdsts] at hbv
      have henv := bindVals_one hbv
      subst henv
      have hinv' := inv_insert_fresh (val := .int 256 at_) hinv huFresh
      have hev' : evalOp (env.insert uSlot (.int 256 at_)) (.var uSlot) = some (.int 256 at_) := by
        simp [evalOp]
      cases restInsts with
      | nil =>
        cases hendk : sw.end_ with
        | load _ _ _ =>
          -- impossible: load needs 1 leftover instruction `[iLast]`
          exfalso
          have hskipEq : ∃ sp1 ty1 rem1, skipZeroFields P nextSp nextTy remPath = (sp1, ty1, rem1) := ⟨_, _, _, rfl⟩
          obtain ⟨sp1, ty1, rem1, hskip⟩ := hskipEq
          rw [skipZeroFields_stepsOk hskip] at hwalk
          cases rem1 with
          | nil =>
            unfold stateWalkStepsOk at hwalk; split at hwalk <;> cases hwalk
            rw [hendk] at hend; simp [stateWalkEndOk] at hend
          | cons s0 rs =>
            cases s0 with
            | field idx =>
              unfold stateWalkStepsOk at hwalk
              cases hf : stateFieldTy? P sp1 ty1 idx <;> rw [hf] at hwalk <;> try cases hwalk
              case some tr =>
                rcases tr with ⟨off, sp2, fty⟩
                cases off with
                | zero => exact skipZeroFields_noZero hskip idx rs rfl sp2 fty hf
                | succ _ => simp at hwalk
            | index idx =>
              unfold stateWalkStepsOk at hwalk
              cases hix : stateIndexTy? P sp1 ty1 <;> rw [hix] at hwalk <;> simp at hwalk
              cases hop : indexOp? r sw.a idx <;> rw [hop] at hwalk <;> simp at hwalk
            | entry _ => simp [stateWalkStepsOk] at hwalk
            | variantField _ _ => simp [stateWalkStepsOk] at hwalk
        | store _ _ _ =>
          exfalso
          have hskipEq : ∃ sp1 ty1 rem1, skipZeroFields P nextSp nextTy remPath = (sp1, ty1, rem1) := ⟨_, _, _, rfl⟩
          obtain ⟨sp1, ty1, rem1, hskip⟩ := hskipEq
          rw [skipZeroFields_stepsOk hskip] at hwalk
          cases rem1 with
          | nil =>
            unfold stateWalkStepsOk at hwalk; split at hwalk <;> cases hwalk
            rw [hendk] at hend; simp [stateWalkEndOk] at hend
          | cons s0 rs =>
            cases s0 with
            | field idx =>
              unfold stateWalkStepsOk at hwalk
              cases hf : stateFieldTy? P sp1 ty1 idx <;> rw [hf] at hwalk <;> try cases hwalk
              case some tr =>
                rcases tr with ⟨off, sp2, fty⟩
                cases off with
                | zero => exact skipZeroFields_noZero hskip idx rs rfl sp2 fty hf
                | succ _ => simp at hwalk
            | index idx =>
              unfold stateWalkStepsOk at hwalk
              cases hix : stateIndexTy? P sp1 ty1 <;> rw [hix] at hwalk <;> simp at hwalk
              cases hop : indexOp? r sw.a idx <;> rw [hop] at hwalk <;> simp at hwalk
            | entry _ => simp [stateWalkStepsOk] at hwalk
            | variantField _ _ => simp [stateWalkStepsOk] at hwalk
        | ref v isMut placeTy =>
          rw [hendk] at hthen hend
          simp only [WalkEnd.specThen, Option.some.injEq] at hthen
          subst hthen
          exact .done rfl (walk_finish_ref (a := sw.a) (dU := uSlot :: sw.dU) (spent := sw.spent)
            hinv' hat hwork hev' hatLt (.inl rfl)
            (fun _ _ _ h => h) (fun k hk => by cases hk; exact List.mem_cons_self) hwalk hend hrel)
      | cons j js =>
        let sw' : HeadStateWalk :=
          ⟨sw.B, sw.myBudget, sw.st, sw.a, sw.a', sw.end_,
            .walking nextSp nextTy (.var uSlot) remPath, uSlot :: sw.dU, sw.spent, j :: js⟩
        refine .contWalk (sw' := sw') (W.le_refl G) (CellsKeep.refl base s G) (.refl _ _ _) rfl rfl rfl rfl rfl rfl ?_ hrel
        refine ⟨by simp [sw'], fun k hk => List.mem_cons_of_mem _ (hsub k hk), hbud, hspG, hinv', hat, hendInfo,
          then_, hthen, nextSp, at_, nextTy, remPath, hwork, at_, at_, hev', .inl rfl,
          fun _ _ _ h => h, fun k hk => by cases hk; exact List.mem_cons_self,
          spL, tyL, slotL, dUL, spentL, remL, hwalk, hend⟩
  | walking curSp curTy slotOp remPath =>
    rw [hphk] at hph
    obtain ⟨sp0, slot0, ty0, path0, hwork, specSlot, curSlot, hev, hmod, hwalkPre, hinDU,
      spL, tyL, slotL, dUL, spentL, remL, hwalk, hend⟩ := hph
    have hskipEq : ∃ sp1 ty1 rem1, skipZeroFields P curSp curTy remPath = (sp1, ty1, rem1) := ⟨_, _, _, rfl⟩
    obtain ⟨sp1, ty1, rem1, hskip⟩ := hskipEq
    rw [skipZeroFields_stepsOk hskip] at hwalk
    obtain ⟨specSlot1, hmod1, hwalk1⟩ := skipZeroFields_sound (fr := fr) hskip hmod
    cases rem1 with
    | nil =>
      -- Final instruction: `evm_sload` / `evm_tload` / `evm_sstore` / `evm_tstore`
      unfold stateWalkStepsOk at hwalk
      split at hwalk
      · next hsp1 =>
        cases hwalk
        rw [hrem] at hend
        have hspOr : spL = .storage ∨ spL = .transient := by cases spL <;> simp [stateSpace] at hsp1 ⊢
        have hwalkFull : (walkPlain P fr (.host sp0 slot0 none) ty0 path0 : InterpM Env World _) =
            pure (.host spL specSlot1 none, tyL, []) :=
          hwalkPre _ _ _ (hwalk1 _ _ _ (by simp [walkPlain]))
        cases hendk : sw.end_ with
        | ref _ _ _ => rw [hendk] at hend; simp [stateWalkEndOk] at hend
        | load v sg placeTy =>
          rw [hendk] at hend hthen hendInfo
          simp only [WalkEnd.specThen, Option.some.injEq] at hthen; subst hthen
          cases restInsts with
          | cons _ _ => simp [stateWalkEndOk] at hend
          | nil =>
            unfold stateWalkEndOk at hend; dsimp only at hend
            cases hdsts : i.dsts with
            | nil => rw [hdsts] at hend; simp at hend
            | cons d0 ds =>
              cases ds with
              | cons _ _ => rw [hdsts] at hend; simp at hend
              | nil =>
                rcases d0 with ⟨x, xty⟩
                cases xty <;> rw [hdsts] at hend <;> try (simp at hend; done)
                case int xbits =>
                  by_cases h256 : xbits = 256
                  · subst h256
                    cases hinst : i.inst <;> rw [hinst] at hend <;> try (simp at hend; done)
                    case base bi =>
                      cases bi <;> try (simp at hend; done)
                      case evm eop ops =>
                        cases ops with
                        | nil => simp at hend
                        | cons aop ops' =>
                          cases ops' with
                          | cons _ _ => simp at hend
                          | nil =>
                            simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hend
                            obtain ⟨hc, hend⟩ := hend
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                            obtain ⟨⟨⟨⟨hopOk, haop⟩, hv⟩, hxFresh⟩, hvis⟩ := hc
                            have haopEq := opEq_eq haop; subst haopEq
                            obtain ⟨tinfo, ht, hint⟩ := int256?_some hendInfo
                            cases hrun with
                            | alloca hi => rw [hinst] at hi; cases hi
                            | objAlloc hi => rw [hinst] at hi; cases hi
                            | malloc hi => rw [hinst] at hi; cases hi
                            | exhausted hi => rw [hinst] at hi; cases hi
                            | exit hi =>
                              rw [hinst] at hi
                              rcases hspOr with rfl | rfl <;> (cases eop <;> simp at hopOk)
                              · rw [stepInst_sload_ops hev] at hi; cases hi
                              · rw [stepInst_tload_ops hev] at hi; cases hi
                            | ub hi =>
                              rw [hinst] at hi
                              rcases hspOr with rfl | rfl <;> (cases eop <;> simp at hopOk)
                              · rw [stepInst_sload_ops hev] at hi; cases hi
                              · rw [stepInst_tload_ops hev] at hi; cases hi
                            | step hi hbv =>
                              rw [hinst] at hi
                              have hvalH : ∃ wv, Fe.Sonatina.H.stepInst S.ctx I env hs (.base (.evm eop [aop])) =
                                  .ok [.int 256 wv] hs ∧ wv = stateVal I spL w specSlot1 % 2 ^ 256 := by
                                have huq := uint256_ofNat_eq_of_mod hmod1
                                rcases hspOr with rfl | rfl <;> (cases eop <;> simp at hopOk)
                                · refine ⟨_, stepInst_sload_ops hev, ?_⟩
                                  simp only [stateVal, beq_self_eq_true, ↓reduceIte, hrel.world.1, huq]
                                  exact (Nat.mod_eq_of_lt (slotWord I hs.world.accounts (UInt256.ofNat curSlot)).val.isLt).symm
                                · refine ⟨_, stepInst_tload_ops hev, ?_⟩
                                  have hne : (AddressSpace.transient == AddressSpace.storage) = false := rfl
                                  simp only [stateVal, hne, Bool.false_eq_true, ↓reduceIte, hrel.world.1, huq]
                                  exact (Nat.mod_eq_of_lt ((Option.option (UInt256.ofNat 0)
                                    (fun acc => Std.ExtTreeMap.getD acc.tstorage (UInt256.ofNat curSlot) (UInt256.ofNat 0))
                                    (Std.ExtTreeMap.get? hs.world.accounts I.codeOwner)).val.isLt)).symm
                              obtain ⟨wv, hsi, hwv⟩ := hvalH
                              rw [hsi] at hi; cases hi
                              rw [hdsts] at hbv
                              have henv := bindVals_one hbv; subst henv
                              have hstep1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
                                  ⟨{ fr with work := [.define v (.int ((Sem.IntTy.mk 256 sg).ofPattern wv))] } :: rest⟩ s w := by
                                unfold StepTo
                                simp only [Sem.step, hat.block, expectSome_some, pure_bind, hwork, stepWork,
                                  hwalkFull, afterPlace, loadRef]
                                rcases hspOr with rfl | rfl
                                · rw [loadState]
                                  simp only [typeInfo, ht, expectSome_some, pure_bind, hint, stateRead,
                                    specHost_sload, hwv, stateVal]
                                  simp [UInt256.toNat]; rfl
                                · rw [loadState]
                                  have hne : (AddressSpace.transient == AddressSpace.storage) = false := rfl
                                  simp only [typeInfo, ht, expectSome_some, pure_bind, hint, stateRead,
                                    hwv, stateVal, hne, Bool.false_eq_true, ↓reduceIte]
                                  dsimp only [Fe.EVM.specHost]
                                  simp [Fe.EVM.tload, UInt256.toNat]; rfl
                              have hstep2 : StepTo P (specHost regionLen creations) I
                                  ⟨{ fr with work := [.define v (.int ((Sem.IntTy.mk 256 sg).ofPattern wv))] } :: rest⟩ s w
                                  ⟨({ fr with work := [] }.setVal v (.int ((Sem.IntTy.mk 256 sg).ofPattern wv))).succ :: rest⟩ s w :=
                                stepTo_define P _ I (fr := { fr with work := _ }) hat.flags hat.block hat.stmt rfl (hinv.envSize ▸ hv)
                              refine .done rfl ⟨G, s, w,
                                ({ fr with work := [] }.setVal v (.int ((Sem.IntTy.mk 256 sg).ofPattern wv))).succ,
                                W.le_refl G, CellsKeep.refl base s G, .step hstep1 (.single hstep2), rfl, rfl, ?_, hrel⟩
                              rw [← hend]
                              change Inv G s base P b r _ _ { { sw.a with dU := sw.dU, spent := sw.spent } with
                                dN := (v, .word 256 sg) :: sw.a.dN, dU := x :: sw.dU }
                              refine Inv.setVal hinv (fun j hj => insert_ne (fun h => hxFresh (h ▸ hj)))
                                (fun _ h => List.mem_cons_of_mem _ h) hv (c := .word 256 sg) ?_
                                (fun k hk => by rw [valIs_eq hvis] at hk; cases hk; exact List.mem_cons_self)
                              rw [valIs_eq hvis, Option.bind_some]
                              simp only [evalOp, Std.TreeMap.getElem?_insert_self]
                              have hlt : stateVal I spL w specSlot1 < 2 ^ 256 := by
                                unfold stateVal
                                split <;> exact toNat_lt_pow _
                              rw [hwv]
                              exact ⟨rfl, (Nat.mod_eq_of_lt hlt).trans (pattern_ofPattern sg sg hlt).symm, by decide, Sem.IntTy.ofPattern_fits _ (by simp) _⟩
                  · simp [h256] at hend
        | store op vop placeTy =>
          rw [hendk] at hend hthen hendInfo
          obtain ⟨hi256, ⟨sg', hcl⟩, hrv⟩ := hendInfo
          obtain ⟨sg, hi256'⟩ := Option.isSome_iff_exists.mp hi256
          obtain ⟨tinfo, ht, hint⟩ := int256?_some hi256'
          obtain ⟨xv, hxv, hrx⟩ := hinv.vals op.value (.word 256 sg') hcl
          obtain ⟨n, rfl, hevV⟩ := valRel_word256 hrx
          rw [hrv, Option.bind_some] at hevV
          simp only [WalkEnd.specThen, hxv, Option.bind_some, id_eq, Option.map_some, Option.some.injEq] at hthen
          subst hthen
          cases restInsts with
          | cons _ _ => simp [stateWalkEndOk] at hend
          | nil =>
            unfold stateWalkEndOk at hend; dsimp only at hend
            cases hdsts : i.dsts with
            | cons _ _ => rw [hdsts] at hend; simp at hend
            | nil =>
              rw [hdsts] at hend
              cases hinst : i.inst <;> rw [hinst] at hend <;> try (simp at hend; done)
              case base bi =>
                cases bi <;> try (simp at hend; done)
                case evm eop ops =>
                  cases ops with
                  | nil => simp at hend
                  | cons aop ops1 =>
                    cases ops1 with
                    | nil => simp at hend
                    | cons vop' ops2 =>
                      cases ops2 with
                      | cons _ _ => simp at hend
                      | nil =>
                        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hend
                        obtain ⟨hc, hend⟩ := hend
                        simp only [Bool.and_eq_true] at hc
                        obtain ⟨⟨hopOk, haop⟩, hvopEq⟩ := hc
                        have haop' := opEq_eq haop; subst haop'
                        have hvop' := opEq_eq hvopEq; subst hvop'
                        have huq := uint256_ofNat_eq_of_mod hmod1
                        have hpatEq : UInt256.ofNat ((Sem.IntTy.mk 256 sg').pattern n) =
                            UInt256.ofNat ((Sem.IntTy.mk 256 sg).pattern n) := by
                          unfold UInt256.ofNat
                          apply congrArg UInt256.mk; apply Fin.ext
                          cases sg <;> cases sg' <;> simp [Fin.ofNat, UInt256.size, Sem.IntTy.pattern]
                        cases hrun with
                        | alloca hi => rw [hinst] at hi; cases hi
                        | objAlloc hi => rw [hinst] at hi; cases hi
                        | malloc hi => rw [hinst] at hi; cases hi
                        | exhausted hi => rw [hinst] at hi; cases hi
                        | ub hi =>
                          rw [hinst] at hi
                          rcases hspOr with rfl | rfl <;> (cases eop <;> simp at hopOk)
                          · rw [stepInst_sstore_ops hev hevV] at hi; split at hi <;> cases hi
                          · rw [stepInst_tstore_ops hev hevV] at hi; split at hi <;> cases hi
                        | @exit e hi =>
                          rw [hinst] at hi
                          have hperm : I.perm = false := by
                            rcases hspOr with rfl | rfl <;> (cases eop <;> simp at hopOk)
                            · rw [stepInst_sstore_ops hev hevV] at hi
                              cases hp : I.perm <;> simp [hp] at hi; rfl
                            · rw [stepInst_tstore_ops hev hevV] at hi
                              cases hp : I.perm <;> simp [hp] at hi; rfl
                          have heqE : e = Exit.static := by
                            rcases hspOr with rfl | rfl <;> (cases eop <;> simp at hopOk)
                            · rw [stepInst_sstore_ops hev hevV, hperm] at hi; simp at hi; exact hi.symm
                            · rw [stepInst_tstore_ops hev hevV, hperm] at hi; simp at hi; exact hi.symm
                          subst heqE
                          refine .done rfl ⟨.static, ⟨⟨fr :: rest⟩, s, w, .refl _ _ _, ?_⟩, ⟨.static, rfl, .static⟩⟩
                          unfold StepExits
                          simp only [Sem.step, hat.block, expectSome_some, pure_bind, hwork, stepWork,
                            hwalkFull, afterPlace, storeRef]
                          rcases hspOr with rfl | rfl
                          · rw [storeState]; simp [typeInfo, ht, hint, stateWrite, specHost_sstore, Fe.EVM.sstore, hperm]
                          · rw [storeState]
                            simp only [typeInfo, ht, hint, expectSome_some, pure_bind, stateWrite]
                            dsimp only [Fe.EVM.specHost]
                            simp [Fe.EVM.tstore, hperm]
                        | @step env' hs' vals hi hbv =>
                          rw [hinst] at hi
                          rw [hdsts] at hbv
                          have hperm : I.perm = true := by
                            rcases hspOr with rfl | rfl <;> (cases eop <;> simp at hopOk)
                            · rw [stepInst_sstore_ops hev hevV] at hi
                              cases hp : I.perm <;> simp [hp] at hi; rfl
                            · rw [stepInst_tstore_ops hev hevV] at hi
                              cases hp : I.perm <;> simp [hp] at hi; rfl
                          have hvals_nil : vals = [] := by
                            rcases hspOr with rfl | rfl <;> (cases eop <;> simp at hopOk)
                            · rw [stepInst_sstore_ops hev hevV, hperm] at hi; simp at hi; exact hi.1
                            · rw [stepInst_tstore_ops hev hevV, hperm] at hi; simp at hi; exact hi.1
                          subst hvals_nil
                          have henv : env' = env := by simp [bindVals] at hbv; exact hbv.symm
                          subst henv
                          let w' := stateStored I spL w specSlot1 ((Sem.IntTy.mk 256 sg).pattern n)
                          have hrel' : StRel G s w' hs' := by
                            rcases hspOr with rfl | rfl <;> (cases eop <;> simp at hopOk)
                            · rw [stepInst_sstore_ops hev hevV, hperm] at hi; simp at hi
                              obtain ⟨_, rfl⟩ := hi
                              refine hrel.setWorld ⟨?_, hrel.world.2.1, hrel.world.2.2.1, hrel.world.2.2.2.1,
                                hrel.world.2.2.2.2⟩ rfl rfl rfl
                              simp only [w', stateStored, stored, beq_self_eq_true, ↓reduceIte, hrel.world.1, huq, hpatEq]
                            · rw [stepInst_tstore_ops hev hevV, hperm] at hi; simp at hi
                              obtain ⟨_, rfl⟩ := hi
                              refine hrel.setWorld ⟨?_, hrel.world.2.1, hrel.world.2.2.1, hrel.world.2.2.2.1,
                                hrel.world.2.2.2.2⟩ rfl rfl rfl
                              have hne : (AddressSpace.transient == AddressSpace.storage) = false := rfl
                              simp only [w', stateStored, hne, Bool.false_eq_true, ↓reduceIte, hrel.world.1, huq, hpatEq]; rfl
                          have hstep1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
                              ⟨{ fr with work := [.finish] } :: rest⟩ s w' := by
                            unfold StepTo
                            simp only [Sem.step, hat.block, expectSome_some, pure_bind, hwork, stepWork,
                              hwalkFull, afterPlace, storeRef]
                            rcases hspOr with rfl | rfl
                            · rw [storeState]
                              simp [typeInfo, ht, hint, stateWrite, specHost_sstore, Fe.EVM.sstore, hperm, w',
                                stateStored, stored]; rfl
                            · rw [storeState]
                              simp only [typeInfo, ht, hint, expectSome_some, pure_bind, stateWrite]
                              dsimp only [Fe.EVM.specHost]
                              simp [Fe.EVM.tstore, hperm, w', stateStored]; rfl
                          have hstep2 : StepTo P (specHost regionLen creations) I
                              ⟨{ fr with work := [.finish] } :: rest⟩ s w' ⟨{ fr with work := [] }.succ :: rest⟩ s w' :=
                            stepTo_finish P _ I (fr := { fr with work := [.finish] }) hat.flags hat.block hat.stmt rfl
                          rw [← hend]
                          exact .done rfl ⟨G, s, w', { fr with work := [] }.succ, W.le_refl G, CellsKeep.refl base s G,
                            .step hstep1 (.single hstep2), rfl, rfl, hinv.succ, hrel'⟩
      · cases hwalk
    | cons step restSteps =>
      -- Non-zero `.field`, stride-1 `.index`, or `.entry` (which is a call and impossible under `InstRun`!)
      cases step with
      | variantField _ _ => simp [stateWalkStepsOk] at hwalk
      | entry key =>
        exfalso
        unfold stateWalkStepsOk at hwalk
        rw [hrem] at hwalk
        cases hfe : b.entries.find? (·.collection == ty1) <;> rw [hfe] at hwalk <;> try cases hwalk
        case some entry =>
          cases restInsts with
          | nil => simp at hwalk
          | cons iExt seg' =>
            dsimp only at hwalk
            split at hwalk <;> try cases hwalk
            unfold entryLocateStepOk at hwalk
            cases hinst : i.inst <;> rw [hinst] at hwalk <;> try (simp at hwalk; done)
            case base bi =>
              cases bi <;> try (simp at hwalk; done)
              case call g ops =>
                cases hrun with
                | step hi => rw [hinst] at hi; simp [Fe.Sonatina.H.stepInst] at hi
                | exit hi => rw [hinst] at hi; simp [Fe.Sonatina.H.stepInst] at hi
                | ub hi => rw [hinst] at hi; simp [Fe.Sonatina.H.stepInst] at hi
                | alloca hi => rw [hinst] at hi; cases hi
                | objAlloc hi => rw [hinst] at hi; cases hi
                | malloc hi => rw [hinst] at hi; cases hi
                | exhausted hi => rw [hinst] at hi; cases hi
      | field idx =>
        unfold stateWalkStepsOk at hwalk
        cases hf : stateFieldTy? P sp1 ty1 idx <;> rw [hf] at hwalk <;> try cases hwalk
        case some tr =>
          rcases tr with ⟨off, sp2, fty⟩
          cases hoff0 : off with
          | zero => exact absurd (hoff0 ▸ hf) (skipZeroFields_noZero hskip idx restSteps rfl sp2 fty)
          | succ off' =>
            rw [hoff0] at hwalk; dsimp only at hwalk
            change (if (off' + 1 == 0) = true then _ else if off' + 1 < 2 ^ 256 then _ else none) = _ at hwalk
            simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hwalk
            split at hwalk <;> try cases hwalk
            next hoffLt =>
              rw [hrem] at hwalk; dsimp only at hwalk
              cases hadd : stateAddrAddDU? sw.dU slotOp (.imm 256 (off' + 1)) i <;> rw [hadd] at hwalk <;> try cases hwalk
              case some u1 =>
                unfold stateAddrAddDU? at hadd
                cases hdsts : i.dsts with
                | nil => rw [hdsts] at hadd; simp at hadd
                | cons d0 ds =>
                  cases ds with
                  | cons _ _ => rw [hdsts] at hadd; simp at hadd
                  | nil =>
                    rcases d0 with ⟨u1', u1ty⟩
                    cases hinst : i.inst <;> rw [hinst] at hadd <;> try (simp at hadd; done)
                    case base bi =>
                      cases bi <;> try (simp at hadd; done)
                      case bin bop a1 a2 =>
                        cases bop <;> try (simp at hadd; done)
                        case add =>
                          rw [hdsts] at hadd; dsimp only at hadd
                          split at hadd <;> try cases hadd
                          next hcond =>
                            obtain ⟨hord, huFresh⟩ := hcond
                            have hoffEv : evalOp env (.imm 256 off'.succ) = some (.int 256 off'.succ) := rfl
                            have hsi := stepInst_add_off (c := S.ctx) (I := I) (hs := hs) hev hoffEv hord
                            cases hrun with
                            | alloca hi => rw [hinst] at hi; cases hi
                            | objAlloc hi => rw [hinst] at hi; cases hi
                            | malloc hi => rw [hinst] at hi; cases hi
                            | exhausted hi => rw [hinst] at hi; cases hi
                            | exit hi => rw [hinst, hsi] at hi; cases hi
                            | ub hi => rw [hinst, hsi] at hi; cases hi
                            | step hi hbv =>
                              rw [hinst, hsi] at hi; cases hi
                              rw [hdsts] at hbv
                              have henv := bindVals_one hbv; subst henv
                              have hinv' := inv_insert_fresh (val := .int 256 ((curSlot + off'.succ) % wordMod)) hinv huFresh
                              have hcurLt : (curSlot + off'.succ) % wordMod < wordMod := Nat.mod_lt _ (by decide)
                              obtain ⟨_, _, href⟩ := stateFieldTy?_refStep (fr := fr) (slot := specSlot1) (hoff0 ▸ hf)
                              have hmodEq := add_mod_eq (c := off'.succ) hmod1
                              have hwalkNext : ∀ rEnd tyEnd tail,
                                  (walkPlain P fr (.host sp2 ((curSlot + off'.succ) % wordMod) none) fty restSteps : InterpM Env World _) =
                                    pure (rEnd, tyEnd, tail) →
                                  (walkPlain P fr (.host sp0 slot0 none) ty0 path0 : InterpM Env World _) =
                                    pure (rEnd, tyEnd, tail) := by
                                intro rEnd tyEnd tail hw
                                exact hwalkPre _ _ _ (hwalk1 _ _ _
                                  (walkPlain_trans_step (fun _ h => by cases h) (hmodEq ▸ href) hw))
                              have hev' : evalOp (env.insert u1 (.int 256 ((curSlot + off'.succ) % wordMod))) (.var u1) =
                                  some (.int 256 ((curSlot + off'.succ) % wordMod)) := by simp [evalOp]
                              dsimp only at hwalk
                              cases restInsts with
                              | nil =>
                                cases hendk : sw.end_ with
                                | ref v isMut placeTy =>
                                  rw [hendk] at hthen hend
                                  simp only [WalkEnd.specThen, Option.some.injEq] at hthen; subst hthen
                                  exact .done rfl (walk_finish_ref (a := sw.a) (dU := u1 :: sw.dU) (spent := sw.spent) hinv' hat hwork hev' hcurLt
                                    (.inl rfl) hwalkNext (fun k hk => by cases hk; exact List.mem_cons_self) hwalk hend hrel)
                                | load _ _ _ =>
                                  exfalso
                                  have hsk : ∃ sp3 ty3 rem3, skipZeroFields P sp2 fty restSteps = (sp3, ty3, rem3) := ⟨_, _, _, rfl⟩
                                  obtain ⟨sp3, ty3, rem3, hsk'⟩ := hsk
                                  rw [skipZeroFields_stepsOk hsk'] at hwalk
                                  cases rem3 with
                                  | nil => unfold stateWalkStepsOk at hwalk; split at hwalk <;> cases hwalk; rw [hendk] at hend; simp [stateWalkEndOk] at hend
                                  | cons s0 rs =>
                                    cases s0 with
                                    | field j =>
                                      unfold stateWalkStepsOk at hwalk
                                      cases hfj : stateFieldTy? P sp3 ty3 j <;> rw [hfj] at hwalk <;> try cases hwalk
                                      case some t3 => rcases t3 with ⟨o3, s3, ft3⟩; cases o3 with | zero => exact skipZeroFields_noZero hsk' j rs rfl s3 ft3 hfj | succ _ => simp at hwalk
                                    | index j => unfold stateWalkStepsOk at hwalk; cases hi : stateIndexTy? P sp3 ty3 <;> cases ho : indexOp? r sw.a j <;> simp [hi, ho] at hwalk
                                    | entry _ => simp [stateWalkStepsOk] at hwalk
                                    | variantField _ _ => simp [stateWalkStepsOk] at hwalk
                                | store _ _ _ =>
                                  exfalso
                                  have hsk : ∃ sp3 ty3 rem3, skipZeroFields P sp2 fty restSteps = (sp3, ty3, rem3) := ⟨_, _, _, rfl⟩
                                  obtain ⟨sp3, ty3, rem3, hsk'⟩ := hsk
                                  rw [skipZeroFields_stepsOk hsk'] at hwalk
                                  cases rem3 with
                                  | nil => unfold stateWalkStepsOk at hwalk; split at hwalk <;> cases hwalk; rw [hendk] at hend; simp [stateWalkEndOk] at hend
                                  | cons s0 rs =>
                                    cases s0 with
                                    | field j =>
                                      unfold stateWalkStepsOk at hwalk
                                      cases hfj : stateFieldTy? P sp3 ty3 j <;> rw [hfj] at hwalk <;> try cases hwalk
                                      case some t3 => rcases t3 with ⟨o3, s3, ft3⟩; cases o3 with | zero => exact skipZeroFields_noZero hsk' j rs rfl s3 ft3 hfj | succ _ => simp at hwalk
                                    | index j => unfold stateWalkStepsOk at hwalk; cases hi : stateIndexTy? P sp3 ty3 <;> cases ho : indexOp? r sw.a j <;> simp [hi, ho] at hwalk
                                    | entry _ => simp [stateWalkStepsOk] at hwalk
                                    | variantField _ _ => simp [stateWalkStepsOk] at hwalk
                              | cons j js =>
                                let sw' : HeadStateWalk :=
                                  ⟨sw.B, sw.myBudget, sw.st, sw.a, sw.a', sw.end_,
                                    .walking sp2 fty (.var u1) restSteps, u1 :: sw.dU, sw.spent, j :: js⟩
                                refine .contWalk (sw' := sw') (W.le_refl G) (CellsKeep.refl base s G) (.refl _ _ _) rfl rfl rfl rfl rfl rfl ?_ hrel
                                refine ⟨by simp [sw'], fun k hk => List.mem_cons_of_mem _ (hsub k hk), hbud, hspG, hinv', hat, hendInfo,
                                  then_, hthen, sp0, slot0, ty0, path0, hwork, (curSlot + off'.succ) % wordMod,
                                  (curSlot + off'.succ) % wordMod, hev', .inl rfl, hwalkNext,
                                  fun k hk => by cases hk; exact List.mem_cons_self,
                                  spL, tyL, slotL, dUL, spentL, remL, hwalk, hend⟩
      | index idx =>
        unfold stateWalkStepsOk at hwalk
        cases hiT : stateIndexTy? P sp1 ty1 <;> rw [hiT] at hwalk <;> try cases hwalk
        case some pair =>
          rcases pair with ⟨sp2, ety⟩
          cases hiOp : indexOp? r sw.a idx <;> rw [hiOp] at hwalk <;> try cases hwalk
          case some idxOp =>
            rw [hrem] at hwalk; dsimp only at hwalk
            cases hadd : stateAddrAddDU? sw.dU slotOp idxOp i <;> rw [hadd] at hwalk <;> try cases hwalk
            case some u1 =>
              -- Evaluate `idxOp` under `hinv` (note `hinv` has `sw.a.dN` and `sw.dU`, so `indexOp?_inv` works directly!)
              have hiOp' : indexOp? r { sw.a with dU := sw.dU, spent := sw.spent } idx = some idxOp := by
                cases idx <;> simpa [indexOp?, Abs.cls] using hiOp
              obtain ⟨off, hoffLt, hevOff, hidxNat⟩ := indexOp?_inv hinv hiOp'
              have hidxNat' : (indexNat fr idx : InterpM Env World Nat) = pure off := by
                cases idx <;> simpa [indexNat, Frame.value] using hidxNat
              unfold stateAddrAddDU? at hadd
              cases hdsts : i.dsts with
              | nil => rw [hdsts] at hadd; simp at hadd
              | cons d0 ds =>
                cases ds with
                | cons _ _ => rw [hdsts] at hadd; simp at hadd
                | nil =>
                  rcases d0 with ⟨u1, u1ty⟩
                  cases hinst : i.inst <;> rw [hinst] at hadd <;> try (simp at hadd; done)
                  case base bi =>
                    cases bi <;> try (simp at hadd; done)
                    case bin bop a1 a2 =>
                      cases bop <;> try (simp at hadd; done)
                      case add =>
                        rw [hdsts] at hadd; dsimp only at hadd
                        split at hadd <;> try cases hadd
                        next hcond =>
                          obtain ⟨hord, huFresh⟩ := hcond
                          have hsi := stepInst_add_off (c := S.ctx) (I := I) (hs := hs) hev hevOff hord
                          cases hrun with
                          | alloca hi => rw [hinst] at hi; cases hi
                          | objAlloc hi => rw [hinst] at hi; cases hi
                          | malloc hi => rw [hinst] at hi; cases hi
                          | exhausted hi => rw [hinst] at hi; cases hi
                          | exit hi => rw [hinst, hsi] at hi; cases hi
                          | ub hi => rw [hinst, hsi] at hi; cases hi
                          | step hi hbv =>
                            rw [hinst, hsi] at hi; cases hi
                            rw [hdsts] at hbv
                            have henv := bindVals_one hbv; subst henv
                            have hinv' := inv_insert_fresh (val := .int 256 ((curSlot + off) % wordMod)) hinv huFresh
                            have hcurLt : (curSlot + off) % wordMod < wordMod := Nat.mod_lt _ (by decide)
                            obtain ⟨_, _, href⟩ := stateIndexTy?_refStep (slot := specSlot1) hiT hidxNat'
                            have hmodEq := add_mod_eq (c := off) hmod1
                            have hwalkNext : ∀ rEnd tyEnd tail,
                                (walkPlain P fr (.host sp2 ((curSlot + off) % wordMod) none) ety restSteps : InterpM Env World _) =
                                  pure (rEnd, tyEnd, tail) →
                                (walkPlain P fr (.host sp0 slot0 none) ty0 path0 : InterpM Env World _) =
                                  pure (rEnd, tyEnd, tail) := by
                              intro rEnd tyEnd tail hw
                              exact hwalkPre _ _ _ (hwalk1 _ _ _
                                (walkPlain_trans_step (fun _ h => by cases h) (hmodEq ▸ href) hw))
                            have hev' : evalOp (env.insert u1 (.int 256 ((curSlot + off) % wordMod))) (.var u1) =
                                some (.int 256 ((curSlot + off) % wordMod)) := by simp [evalOp]
                            dsimp only at hwalk
                            cases restInsts with
                            | nil =>
                              cases hendk : sw.end_ with
                              | ref v isMut placeTy =>
                                rw [hendk] at hthen hend
                                simp only [WalkEnd.specThen, Option.some.injEq] at hthen; subst hthen
                                exact .done rfl (walk_finish_ref (a := sw.a) (dU := u1 :: sw.dU) (spent := sw.spent) hinv' hat hwork hev' hcurLt
                                  (.inl rfl) hwalkNext (fun k hk => by cases hk; exact List.mem_cons_self) hwalk hend hrel)
                              | load _ _ _ =>
                                exfalso
                                have hsk : ∃ sp3 ty3 rem3, skipZeroFields P sp2 ety restSteps = (sp3, ty3, rem3) := ⟨_, _, _, rfl⟩
                                obtain ⟨sp3, ty3, rem3, hsk'⟩ := hsk
                                rw [skipZeroFields_stepsOk hsk'] at hwalk
                                cases rem3 with
                                | nil => unfold stateWalkStepsOk at hwalk; split at hwalk <;> cases hwalk; rw [hendk] at hend; simp [stateWalkEndOk] at hend
                                | cons s0 rs =>
                                  cases s0 with
                                  | field j =>
                                    unfold stateWalkStepsOk at hwalk
                                    cases hfj : stateFieldTy? P sp3 ty3 j <;> rw [hfj] at hwalk <;> try cases hwalk
                                    case some t3 => rcases t3 with ⟨o3, s3, ft3⟩; cases o3 with | zero => exact skipZeroFields_noZero hsk' j rs rfl s3 ft3 hfj | succ _ => simp at hwalk
                                  | index j => unfold stateWalkStepsOk at hwalk; cases hi : stateIndexTy? P sp3 ty3 <;> cases ho : indexOp? r sw.a j <;> simp [hi, ho] at hwalk
                                  | entry _ => simp [stateWalkStepsOk] at hwalk
                                  | variantField _ _ => simp [stateWalkStepsOk] at hwalk
                              | store _ _ _ =>
                                exfalso
                                have hsk : ∃ sp3 ty3 rem3, skipZeroFields P sp2 ety restSteps = (sp3, ty3, rem3) := ⟨_, _, _, rfl⟩
                                obtain ⟨sp3, ty3, rem3, hsk'⟩ := hsk
                                rw [skipZeroFields_stepsOk hsk'] at hwalk
                                cases rem3 with
                                | nil => unfold stateWalkStepsOk at hwalk; split at hwalk <;> cases hwalk; rw [hendk] at hend; simp [stateWalkEndOk] at hend
                                | cons s0 rs =>
                                  cases s0 with
                                  | field j =>
                                    unfold stateWalkStepsOk at hwalk
                                    cases hfj : stateFieldTy? P sp3 ty3 j <;> rw [hfj] at hwalk <;> try cases hwalk
                                    case some t3 => rcases t3 with ⟨o3, s3, ft3⟩; cases o3 with | zero => exact skipZeroFields_noZero hsk' j rs rfl s3 ft3 hfj | succ _ => simp at hwalk
                                  | index j => unfold stateWalkStepsOk at hwalk; cases hi : stateIndexTy? P sp3 ty3 <;> cases ho : indexOp? r sw.a j <;> simp [hi, ho] at hwalk
                                  | entry _ => simp [stateWalkStepsOk] at hwalk
                                  | variantField _ _ => simp [stateWalkStepsOk] at hwalk
                            | cons j js =>
                              let sw' : HeadStateWalk :=
                                ⟨sw.B, sw.myBudget, sw.st, sw.a, sw.a', sw.end_,
                                  .walking sp2 ety (.var u1) restSteps, u1 :: sw.dU, sw.spent, j :: js⟩
                              refine .contWalk (sw' := sw') (W.le_refl G) (CellsKeep.refl base s G) (.refl _ _ _) rfl rfl rfl rfl rfl rfl ?_ hrel
                              refine ⟨by simp [sw'], fun k hk => List.mem_cons_of_mem _ (hsub k hk), hbud, hspG, hinv', hat, hendInfo,
                                then_, hthen, sp0, slot0, ty0, path0, hwork, (curSlot + off) % wordMod,
                                (curSlot + off) % wordMod, hev', .inl rfl, hwalkNext,
                                fun k hk => by cases hk; exact List.mem_cons_self,
                                spL, tyL, slotL, dUL, spentL, remL, hwalk, hend⟩

private theorem entryLocateStepOk_spec {B : Budgets} {myBudget : Nat} {P : Program} {fns : List FnRec}
    {r : FnRec} {a : Abs} {sp : AddressSpace} {slotOp : Fe.Sonatina.Operand} {dU : List Nat} {spent : Nat}
    {entry : EntryLocate} {key : ValueId} {iCall iExt : HStmt}
    {g : String} {ops : List Fe.Sonatina.Operand}
    {uSlot : Nat} {sp' : AddressSpace} {dU' : List Nat} {spent' : Nat}
    (hinst : iCall.inst = .base (.call g ops))
    (h : entryLocateStepOk B myBudget P fns r a sp slotOp dU spent entry key iCall iExt =
      some (uSlot, sp', dU', spent')) :
    ∃ tmp tmpTy uTy op0 op1 opKey r' keyCls keyParamCls,
      iCall.dsts = [(tmp, tmpTy)] ∧
      ops = [op0, op1, opKey] ∧
      iExt.dsts = [(uSlot, uTy)] ∧
      iExt.inst = .extractConst (.var tmp) 0 ∧
      tmp ∉ dU ∧ uSlot ∉ tmp :: dU ∧
      recOf fns g = some r' ∧
      a.cls key = some keyCls ∧
      r'.params = [⟨.param 0, .stateRef sp⟩, ⟨.param 1, .word 256 false⟩, ⟨.param 2, keyParamCls⟩] ∧
      stateSpace sp = true ∧
      stateSpace sp' = true ∧
      sp' = pinnedSpace P entry.entryTy (entry.space.getD sp) ∧
      r'.func? = some entry.locate ∧
      r'.arity = 3 ∧
      r'.ret = locationClass ∧
      opEq op0 slotOp = true ∧
      opEq op1 slotOp = true ∧
      valIs r key (some opKey) = true ∧
      (keyParamCls = keyCls ∨ (keyParamCls = .snap keyCls ∧ keyCls.nonRef = true)) ∧
      spent + budgetOf B g ≤ myBudget ∧
      dU' = uSlot :: tmp :: dU ∧
      spent' = spent + budgetOf B g := by
  unfold entryLocateStepOk at h
  rw [hinst] at h
  split at h
  · next tmp tmpTy g' op0 op1 opKey uSlot' uTy tmp' hd1 hi1 hd2 hi2 =>
    cases hi1
    split at h
    · next hfresh =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfresh
      obtain ⟨⟨htmpEq, htmpF⟩, huF⟩ := hfresh
      subst htmpEq
      split at h
      · next r' keyCls hrec hck =>
        dsimp only at h
        split at h
        · next sp0 keyParamCls hps =>
          split at h
          · next hc =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp1, hsp2⟩, hspEq⟩, hfn⟩, har⟩, hret⟩, hop0⟩, hop1⟩, hvk⟩, hkp⟩, hbud⟩ := hc
            subst hspEq
            exact ⟨tmp', tmpTy, uTy, op0, op1, opKey, r', keyCls, keyParamCls,
              hd1, rfl, hd2, hi2, htmpF, huF, hrec, hck, hps, hsp1, hsp2, rfl, hfn, har, hret,
              hop0, hop1, hvk, hkp, hbud, rfl, rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- Helper: when a `HeadStateWalk` is at a `call g ops` instruction, it must be in a `.entry` locate step. -/
private theorem walk_at_call_entry {B : Budgets} {myBudget : Nat} {P : Program} {fns : List FnRec} {b : Body} {r : FnRec}
    {a a' : Abs} {end_ : WalkEnd} {curSp spL : AddressSpace} {curTy tyL : TypeId}
    {slotOp slotL : Fe.Sonatina.Operand} {dU dUL : List Nat} {spent spentL : Nat}
    {remPath : List Step} {i : HStmt} {restInsts remL : List HStmt} {g : String} {ops : List Fe.Sonatina.Operand}
    (hinst : i.inst = .base (.call g ops))
    (hwalk : stateWalkStepsOk B myBudget P fns b r a curSp curTy slotOp dU spent remPath (i :: restInsts) =
      some (spL, tyL, slotL, dUL, spentL, remL))
    (hend : stateWalkEndOk P b r a end_ spL slotL dUL spentL remL = some a') :
    ∃ sp1 ty1 key restSteps entry iExt seg' uSlot sp' dU' spent',
      skipZeroFields P curSp curTy remPath = (sp1, ty1, .entry key :: restSteps) ∧
      b.entries.find? (·.collection == ty1) = some entry ∧
      restInsts = iExt :: seg' ∧
      entry.codec = none ∧
      entryLocateStepOk B myBudget P fns r a sp1 slotOp dU spent entry key i iExt =
        some (uSlot, sp', dU', spent') ∧
      stateWalkStepsOk B myBudget P fns b r a sp' entry.entryTy (.var uSlot) dU' spent' restSteps seg' =
        some (spL, tyL, slotL, dUL, spentL, remL) := by
  have hsk : ∃ sp1 ty1 rem1, skipZeroFields P curSp curTy remPath = (sp1, ty1, rem1) := ⟨_, _, _, rfl⟩
  obtain ⟨sp1, ty1, rem1, hskip⟩ := hsk
  rw [skipZeroFields_stepsOk hskip] at hwalk
  cases rem1 with
  | nil =>
    unfold stateWalkStepsOk at hwalk
    split at hwalk
    · cases hwalk
      cases end_ <;> cases restInsts <;> simp [stateWalkEndOk, hinst] at hend
    · cases hwalk
  | cons step restSteps =>
    cases step with
    | variantField _ _ => simp [stateWalkStepsOk] at hwalk
    | field idx =>
      unfold stateWalkStepsOk at hwalk
      cases hf : stateFieldTy? P sp1 ty1 idx with
      | none => rw [hf] at hwalk; simp at hwalk
      | some tr =>
        rw [hf] at hwalk
        rcases tr with ⟨off, sp2, fty⟩
        cases off with
        | zero => exact absurd hf (skipZeroFields_noZero hskip idx restSteps rfl sp2 fty)
        | succ o' =>
          change (if (o' + 1 == 0) = true then _ else if o' + 1 < 2 ^ 256 then _ else none) = _ at hwalk
          simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hwalk
          split at hwalk
          · cases hadd : stateAddrAddDU? dU slotOp (.imm 256 (o' + 1)) i with
            | none => rw [hadd] at hwalk; simp at hwalk
            | some u1 => simp [stateAddrAddDU?, hinst] at hadd
          · cases hwalk
    | index idx =>
      unfold stateWalkStepsOk at hwalk
      cases hix : stateIndexTy? P sp1 ty1 with
      | none => rw [hix] at hwalk; simp at hwalk
      | some pair =>
        cases hop : indexOp? r a idx with
        | none => rw [hix, hop] at hwalk; simp at hwalk
        | some idxOp =>
          rw [hix, hop] at hwalk
          dsimp only at hwalk
          cases hadd : stateAddrAddDU? dU slotOp idxOp i with
          | none => rw [hadd] at hwalk; simp at hwalk
          | some u1 => simp [stateAddrAddDU?, hinst] at hadd
    | entry key =>
      unfold stateWalkStepsOk at hwalk
      cases hfe : b.entries.find? (·.collection == ty1) with
      | none => rw [hfe] at hwalk; simp at hwalk
      | some entry =>
        rw [hfe] at hwalk
        cases restInsts with
        | nil => simp at hwalk
        | cons iExt seg' =>
          dsimp only at hwalk
          split at hwalk
          · next hcod =>
            cases hel : entryLocateStepOk B myBudget P fns r a sp1 slotOp dU spent entry key i iExt with
            | none => rw [hel] at hwalk; simp at hwalk
            | some quad =>
              rcases quad with ⟨uSlot, sp', dU', spent'⟩
              rw [hel] at hwalk
              have hcodNone : entry.codec = none := by cases hc : entry.codec <;> simp_all
              exact ⟨sp1, ty1, key, restSteps, entry, iExt, seg', uSlot, sp', dU', spent',
                hskip, hfe, rfl, hcodNone, hel, hwalk⟩
          · cases hwalk

/-- Helper: extract the `.entry` call facts when the head instruction of `sw.remInsts` is `call g ops`. -/
theorem HeadStateWalk.call_facts {P : Program} {fns : List FnRec} {b : Body} {r : FnRec} {blk : Block}
    {G : W} {s : InterpState} {base : Nat} {fr : Frame} {env : HEnv}
    {sw : HeadStateWalk} {i : HStmt} {restInsts : List HStmt} {g : String} {ops : List Fe.Sonatina.Operand}
    (hrem : sw.remInsts = i :: restInsts)
    (hinst : i.inst = .base (.call g ops))
    (hval : sw.Valid P fns b r blk G s base fr env) :
    sw.spent + budgetOf sw.B g ≤ sw.myBudget := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hph⟩ := hval
  cases hphk : sw.phase with
  | afterLocate tmp nextSp nextTy remPath =>
    rw [hphk] at hph
    obtain ⟨_, _, _, _, _, _, _, _, iExt, _, hrem', _, hinst', -⟩ := hph
    rw [hrem] at hrem'; cases hrem'; rw [hinst] at hinst'; cases hinst'
  | walking curSp curTy slotOp remPath =>
    rw [hphk] at hph
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwalk, hend⟩ := hph
    rw [hrem] at hwalk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hel, _⟩ := walk_at_call_entry hinst hwalk hend
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbud, _, _⟩ :=
      entryLocateStepOk_spec hinst hel
    exact hbud

/-- Execute a `call %locate` instruction of a `HeadStateWalk` (return case) via `CalleeRetB`. -/
theorem HeadStateWalk.stepCall {S : HSection} {P : Program} {fns : List FnRec} {b : Body} {r : FnRec} {blk : Block}
    {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {G : W} {s : InterpState} {w : World} {base : Nat} {fr : Frame} {env env' : HEnv} {rest : List Frame}
    {hs hs' : Fe.Sonatina.H.State} {sw : HeadStateWalk} {i : HStmt} {restInsts : List HStmt}
    {g : String} {ops : List Fe.Sonatina.Operand} {vs vals : List Fe.Sonatina.H.Val}
    (hrem : sw.remInsts = i :: restInsts)
    (hinst : i.inst = .base (.call g ops))
    (ha : ops.mapM (evalOp env) = some vs)
    (hcall : ExecFunc S I g vs hs (.ret vals hs'))
    (hbv : bindVals S.module.structs env i.dsts vals = some env')
    (hc : CalleeRetB sw.B P (specHost regionLen creations) I fns g vs G s w vals hs')
    (hval : sw.Valid P fns b r blk G s base fr env) :
    WalkStepRes sw.B sw.myBudget P (specHost regionLen creations) I fns base b r blk rest G s w fr sw.a' restInsts (.cont env' hs') := by
  obtain ⟨_, hsub, hbud, hspG, hinv, hat, hendInfo, then_, hthen, hph⟩ := hval
  cases hphk : sw.phase with
  | afterLocate tmp nextSp nextTy remPath =>
    rw [hphk] at hph
    obtain ⟨_, _, _, _, _, _, _, _, iExt, _, hrem', _, hinst', -⟩ := hph
    rw [hrem] at hrem'; cases hrem'; rw [hinst] at hinst'; cases hinst'
  | walking curSp curTy slotOp remPath =>
    rw [hphk] at hph
    obtain ⟨sp0, slot0, ty0, path0, hwork, specSlot, curSlot, hev, hmod, hwalkPre, hinDU,
      spL, tyL, slotL, dUL, spentL, remL, hwalk, hend⟩ := hph
    rw [hrem] at hwalk
    obtain ⟨sp1, ty1, key, restSteps, entry, iExt, seg', uSlot, sp', dU', spent',
      hskip, hfe, hrestEq, hcodec, hel, hwalkAfter⟩ := walk_at_call_entry hinst hwalk hend
    subst hrestEq
    obtain ⟨specSlot1, hmod1, hwalk1⟩ := skipZeroFields_sound (fr := fr) hskip hmod
    obtain ⟨tmp, tmpTy, uTy, op0, op1, opKey, r', keyCls, keyParamCls,
      hdsts, hopsEq, hdsts2, hinst2, htmpFresh, huSlotFresh, hrec, hck, hps, hsp1, hsp2, hspEq,
      hrfid, harity, hret, hop0, hop1, hkeyVal, hkeyOk, hbudNew, hdU'Eq, hspent'Eq⟩ :=
      entryLocateStepOk_spec hinst hel
    subst hopsEq hdU'Eq hspent'Eq
    rw [opEq_eq hop0, opEq_eq hop1] at ha
    obtain ⟨kVal, hkEnv, hkRel⟩ := hinv.vals key keyCls hck
    rw [valIs_eq hkeyVal, Option.bind_some] at hkRel
    simp only [List.mapM_cons, List.mapM_nil, hev, Option.pure_def] at ha
    cases hevK : evalOp env opKey with
    | none => rw [hevK] at ha; simp at ha
    | some hKey =>
      rw [hevK] at ha hkRel
      cases ha
      have hcurLt : curSlot < 2 ^ 256 := execFunc_arg0_int256_lt hcall
      have hspecEq : specSlot1 = curSlot := by
        rcases hmod1 with h1 | h2
        · exact h1
        · rw [h2, wordMod, Nat.mod_eq_of_lt hcurLt]
      have hwalkEntry : (walkPlain P fr (.host sp0 slot0 none) ty0 path0 : InterpM Env World _) =
          pure (.host sp1 curSlot none, ty1, .entry key :: restSteps) :=
        hwalkPre _ _ _ (hwalk1 _ _ _ (by simp [walkPlain, hspecEq]))
      obtain ⟨f', func, owner, proj, dimpl, res, body', hf', hfunc, hfk, hrun⟩ := hc r' hrec
      rw [hrfid] at hf'; cases hf'
      have hargsB : ArgsRelB G s r' #[.ref (.host sp1 curSlot none), .int curSlot, kVal] #[]
          [.int 256 curSlot, .int 256 curSlot, hKey] := by
        refine ⟨by simp [harity], by simp [hps], ?_, fun _ _ h => by simp at h⟩
        intro j p x hpj hxj
        rw [hps] at hpj
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hpj hxj
          subst hpj hxj
          exact ⟨.ref (.host sp1 curSlot none), rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
        | succ j1 =>
          cases j1 with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hpj hxj
            subst hpj hxj
            refine ⟨.int curSlot, rfl, ⟨rfl, ?_, by decide, ?_⟩⟩
            · simp only [Sem.IntTy.pattern]; omega
            · simp [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max]; omega
          | succ j2 =>
            cases j2 with
            | zero =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hpj hxj
              subst hpj hxj
              simp only [InputRelB]
              refine ⟨kVal, rfl, ?_⟩
              rcases hkeyOk with rfl | ⟨rfl, hnr⟩
              · cases keyParamCls <;> first | exact .inl hkRel | exact hkRel
              · exact .inr ⟨ValRel.nonRef hnr hkRel, hkRel⟩
            | succ j3 => simp at hpj
      let frPark : Frame := { fr with work := [.located entry sp1 restSteps then_], pending := some ⟨.item, #[]⟩ }
      have hecLoc : true = true → ErasedCapsRel P r' #[.ref (.host sp1 curSlot none), .int curSlot, kVal] := by
        intro _ idx av hidx hav
        have hclsEr : (((r'.params.find? (·.input == .param idx)).map (·.cls)).getD .erased == .erased) = true := by
          unfold isErasedCapParamP at hidx
          rw [hrfid, Option.bind_some, hfunc] at hidx
          simp only [hfk, isErasedCapParam, Bool.and_eq_true] at hidx
          exact hidx.1
        rw [hps] at hclsEr
        cases idx with
        | zero => simp at hclsEr
        | succ i1 =>
          cases i1 with
          | zero => simp at hclsEr
          | succ i2 =>
            cases i2 with
            | zero =>
              have hclsEr' : keyParamCls = .erased := by
                have h2 : (keyParamCls == .erased) = true := hclsEr
                exact beq_iff_eq.mp h2
              rcases hkeyOk with rfl | ⟨rfl, _⟩
              · rw [hclsEr'] at hkRel; cases kVal <;> simp [ValRel] at hkRel
              · cases hclsEr'
            | succ _ => simp at hav
      obtain ⟨G', locVal, s', w', hG, hspNew, hkKeep, ⟨fr₀, s₀, w₀, frR, hent, hstepsLoc, hatr⟩, hlocRel, hrel'⟩ :=
        hrun #[.ref (.host sp1 curSlot none), .int curSlot, kVal] #[] (frPark :: rest) hargsB hecLoc
      rw [hret] at hlocRel
      rw [hdsts] at hbv
      obtain ⟨hv1, rfl⟩ : ∃ hv1, vals = [hv1] := by
        unfold bindVals at hbv
        split at hbv
        · next hl =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.length_cons, List.length_nil] at hl
          exact List.length_eq_one_iff.mp hl.1.symm
        · cases hbv
      have henvEq := bindVals_one hbv
      subst henvEq
      -- Invert `ValRel G' s' locationClass locVal (some hv1)`
      obtain ⟨fs, rfl⟩ : ∃ fs, locVal = .agg fs := by
        cases locVal <;> first | exact ⟨_, rfl⟩ | (cases hv1 <;> simp [locationClass, ValRel] at hlocRel)
      obtain ⟨hfs, rfl⟩ : ∃ hfs, hv1 = .agg hfs := by
        cases hv1 <;> first | exact ⟨_, rfl⟩ | simp [locationClass, ValRel] at hlocRel
      simp only [locationClass] at hlocRel
      rcases fs with ⟨fsL⟩
      change FieldsRel G' s' _ fsL hfs at hlocRel
      cases fsL with
      | nil => cases hfs <;> simp [FieldsRel] at hlocRel
      | cons f0 fs1 =>
        cases hfs with
        | nil => simp [FieldsRel] at hlocRel
        | cons hf0 hfs1 =>
          simp only [FieldsRel] at hlocRel
          obtain ⟨hf0Rel, hlocRel⟩ := hlocRel
          cases fs1 with
          | nil => cases hfs1 <;> simp [FieldsRel] at hlocRel
          | cons f1 fs2 =>
            cases hfs1 with
            | nil => simp [FieldsRel] at hlocRel
            | cons hf1 hfs2 =>
              simp only [FieldsRel] at hlocRel
              obtain ⟨hf1Rel, hlocRel⟩ := hlocRel
              cases fs2 with
              | cons _ _ => cases hfs2 <;> simp [FieldsRel] at hlocRel
              | nil =>
                cases hfs2 with
                | cons _ _ => simp [FieldsRel] at hlocRel
                | nil =>
                  obtain ⟨n0, rfl⟩ : ∃ n0, f0 = .int n0 := by
                    cases f0 <;> first | exact ⟨_, rfl⟩ | (cases hf0 <;> simp [ValRel] at hf0Rel)
                  obtain ⟨b0, w0', rfl⟩ : ∃ b0 w0', hf0 = .int b0 w0' := by
                    cases hf0 <;> first | exact ⟨_, _, rfl⟩ | simp [ValRel] at hf0Rel
                  obtain ⟨n1, rfl⟩ : ∃ n1, f1 = .int n1 := by
                    cases f1 <;> first | exact ⟨_, rfl⟩ | (cases hf1 <;> simp [ValRel] at hf1Rel)
                  obtain ⟨b1, w1', rfl⟩ : ∃ b1 w1', hf1 = .int b1 w1' := by
                    cases hf1 <;> first | exact ⟨_, _, rfl⟩ | simp [ValRel] at hf1Rel
                  obtain ⟨rfl, rfl, _, hfit0⟩ := hf0Rel
                  obtain ⟨rfl, rfl, _, hfit1⟩ := hf1Rel
                  simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, decide_eq_true_eq] at hfit0 hfit1
                  have hpat0 : (Sem.IntTy.mk 256 false).pattern n0 = n0.toNat := by
                    simp only [Sem.IntTy.pattern]
                    rw [Int.emod_eq_of_lt hfit0.1 (by omega : n0 < ((2 ^ 256 : Nat) : Int))]
                  have hpat1 : (Sem.IntTy.mk 256 false).pattern n1 = n1.toNat := by
                    simp only [Sem.IntTy.pattern]
                    rw [Int.emod_eq_of_lt hfit1.1 (by omega : n1 < ((2 ^ 256 : Nat) : Int))]
                  rw [hpat0, hpat1]
                  have hstepWalk : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
                      ⟨{ fr with work := [.call entry.locate #[.ref (.host sp1 curSlot none), .int curSlot, kVal],
                        .located entry sp1 restSteps then_] } :: rest⟩ s w := by
                    unfold StepTo
                    simp only [Sem.step, hat.block, expectSome_some, pure_bind, hwork, stepWork,
                      hwalkEntry, hinv.body ▸ hfe, Frame.value, hkEnv]
                    rfl
                  have hstepCall : StepTo P (specHost regionLen creations) I
                      ⟨{ fr with work := [.call entry.locate #[.ref (.host sp1 curSlot none), .int curSlot, kVal],
                        .located entry sp1 restSteps then_] } :: rest⟩ s w
                      ⟨fr₀ :: frPark :: rest⟩ s₀ w₀ := by
                    unfold StepTo
                    unfold EnterOk at hent
                    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
                      hfunc, hfk, frPark, go_map, go_bind, Fe.M.exec_bind, hent, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                  let frNext : Frame := { fr with work := [.walk (.host sp' n0.toNat none) entry.entryTy restSteps then_] }
                  have hstepRet : StepTo P (specHost regionLen creations) I
                      ⟨frR :: frPark :: rest⟩ s' w' ⟨frNext :: rest⟩ s' w' := by
                    unfold StepTo
                    obtain ⟨hwkR, hssR, hbrR, hflR, blkR, retR, hblkR, hstR, htermR, hretV⟩ := hatr
                    cases retR with
                    | none => simp [RetVal, unitValue] at hretV
                    | some op =>
                      simp [RetVal] at hretV
                      have hpend : fr.pending = none := hinv.pending
                      simp only [Sem.step, hblkR, hstR, hwkR, expectSome_some, pure_bind, go_bind,
                        hflR, execTerminator, htermR, hssR, hbrR, Array.isEmpty_empty,
                        Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                        Frame.value, hretV, frPark, deliver, hcodec, pinRef, hspEq, frNext,
                        List.append_nil, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, hpend]
                  have hstepsAll : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
                      ⟨frNext :: rest⟩ s' w' :=
                    .step hstepWalk (.step hstepCall (hstepsLoc.trans (.single hstepRet)))
                  have hspG' : G'.spent ≤ sw.spent + budgetOf sw.B g :=
                    Nat.le_trans hspNew (Nat.add_le_add_right hspG _)
                  have hinvMono : Inv G' s' base P b r { frNext with work := [] } env
                      { sw.a with dU := sw.dU, spent := sw.spent + budgetOf sw.B g } :=
                    ⟨hinv.work, hinv.pending, hinv.borrows, hinv.sessions,
                      fun u cu hu => (hinv.vals u cu hu).imp fun _ hc' => ⟨hc'.1, ValRel.mono hG hkKeep _ hc'.2⟩,
                      hinv.rho, hinv.roots.mono hG hkKeep, hinv.varsIn, hinv.body, hinv.flags,
                      hinv.envSize, Nat.le_trans hinv.baseLe hkKeep.1,
                      fun k off len hw => let ⟨hk', hwr⟩ := hinv.written k off len hw; ⟨hk', fun b' o' he => hG.2.2.1 _ (hwr b' o' he)⟩,
                      hspG', hinv.extIn, hinv.extSnaps, hinv.tags⟩
                  have hinv' := inv_insert_fresh (val := .agg [.int 256 n0.toNat, .int 256 n1.toNat]) hinvMono htmpFresh
                  let sw' : HeadStateWalk :=
                    ⟨sw.B, sw.myBudget, sw.st, sw.a, sw.a', sw.end_,
                      .afterLocate tmp sp' entry.entryTy restSteps, tmp :: sw.dU,
                      sw.spent + budgetOf sw.B g, iExt :: seg'⟩
                  refine .contWalk (sw' := sw') hG (hkKeep.mono hinv.baseLe) hstepsAll rfl rfl rfl rfl rfl rfl ?_ hrel'
                  refine ⟨by simp [sw'], fun k hk => List.mem_cons_of_mem _ (hsub k hk),
                    hbudNew, hspG', hinv', hat, hendInfo, then_, hthen,
                    n0.toNat, n1.toNat, rfl, by omega,
                    by simp, List.mem_cons_self, uSlot, uTy, iExt, seg', rfl,
                    hdsts2, hinst2, huSlotFresh,
                    spL, tyL, slotL, dUL, spentL, remL, hwalkAfter, hend⟩

/-- Execute a `call %locate` instruction of a `HeadStateWalk` (halt case) via `CalleeHaltB`. -/
theorem HeadStateWalk.stepCallHalt {S : HSection} {P : Program} {fns : List FnRec} {b : Body} {r : FnRec} {blk : Block}
    {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {G : W} {s : InterpState} {w : World} {base : Nat} {fr : Frame} {env : HEnv} {rest : List Frame}
    {hs : Fe.Sonatina.H.State} {sw : HeadStateWalk} {i : HStmt} {restInsts : List HStmt}
    {g : String} {ops : List Fe.Sonatina.Operand} {vs : List Fe.Sonatina.H.Val} {out : Fe.Sonatina.H.Outcome}
    (hrem : sw.remInsts = i :: restInsts)
    (hinst : i.inst = .base (.call g ops))
    (ha : ops.mapM (evalOp env) = some vs)
    (hcall : ExecFunc S I g vs hs (.halt out))
    (hc : CalleeHaltB P (specHost regionLen creations) I fns g vs G s w out)
    (hq : QuietB rest)
    (hval : sw.Valid P fns b r blk G s base fr env) :
    ∃ e,
      (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s' w' ∧
        StepExits P (specHost regionLen creations) I m s' w' e) ∧
      OutMatches out e := by
  obtain ⟨_, _, _, _, hinv, hat, _, then_, hthen, hph⟩ := hval
  cases hphk : sw.phase with
  | afterLocate tmp nextSp nextTy remPath =>
    rw [hphk] at hph
    obtain ⟨_, _, _, _, _, _, _, _, iExt, _, hrem', _, hinst', -⟩ := hph
    rw [hrem] at hrem'; cases hrem'; rw [hinst] at hinst'; cases hinst'
  | walking curSp curTy slotOp remPath =>
    rw [hphk] at hph
    obtain ⟨sp0, slot0, ty0, path0, hwork, specSlot, curSlot, hev, hmod, hwalkPre, _,
      spL, tyL, slotL, dUL, spentL, remL, hwalk, hend⟩ := hph
    rw [hrem] at hwalk
    obtain ⟨sp1, ty1, key, restSteps, entry, iExt, seg', uSlot, sp', dU', spent',
      hskip, hfe, hrestEq, hcodec, hel, _⟩ := walk_at_call_entry hinst hwalk hend
    subst hrestEq
    obtain ⟨specSlot1, hmod1, hwalk1⟩ := skipZeroFields_sound (fr := fr) hskip hmod
    obtain ⟨tmp, tmpTy, uTy, op0, op1, opKey, r', keyCls, keyParamCls,
      _, hopsEq, _, _, _, _, hrec, hck, hps, _, _, _,
      hrfid, harity, _, hop0, hop1, hkeyVal, hkeyOk, _, _, _⟩ :=
      entryLocateStepOk_spec hinst hel
    subst hopsEq
    rw [opEq_eq hop0, opEq_eq hop1] at ha
    obtain ⟨kVal, hkEnv, hkRel⟩ := hinv.vals key keyCls hck
    rw [valIs_eq hkeyVal, Option.bind_some] at hkRel
    simp only [List.mapM_cons, List.mapM_nil, hev, Option.pure_def] at ha
    cases hevK : evalOp env opKey with
    | none => rw [hevK] at ha; simp at ha
    | some hKey =>
      rw [hevK] at ha hkRel
      cases ha
      have hcurLt : curSlot < 2 ^ 256 := execFunc_arg0_int256_lt hcall
      have hspecEq : specSlot1 = curSlot := by
        rcases hmod1 with h1 | h2
        · exact h1
        · rw [h2, wordMod, Nat.mod_eq_of_lt hcurLt]
      have hwalkEntry : (walkPlain P fr (.host sp0 slot0 none) ty0 path0 : InterpM Env World _) =
          pure (.host sp1 curSlot none, ty1, .entry key :: restSteps) :=
        hwalkPre _ _ _ (hwalk1 _ _ _ (by simp [walkPlain, hspecEq]))
      obtain ⟨f', func, owner, proj, dimpl, res, body', hf', hfunc, hfk, hrun⟩ := hc r' hrec
      rw [hrfid] at hf'; cases hf'
      have hargsB : ArgsRelB G s r' #[.ref (.host sp1 curSlot none), .int curSlot, kVal] #[]
          [.int 256 curSlot, .int 256 curSlot, hKey] := by
        refine ⟨by simp [harity], by simp [hps], ?_, fun _ _ h => by simp at h⟩
        intro j p x hpj hxj
        rw [hps] at hpj
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hpj hxj
          subst hpj hxj
          exact ⟨.ref (.host sp1 curSlot none), rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
        | succ j1 =>
          cases j1 with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hpj hxj
            subst hpj hxj
            refine ⟨.int curSlot, rfl, ⟨rfl, ?_, by decide, ?_⟩⟩
            · simp only [Sem.IntTy.pattern]; omega
            · simp [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max]; omega
          | succ j2 =>
            cases j2 with
            | zero =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hpj hxj
              subst hpj hxj
              simp only [InputRelB]
              refine ⟨kVal, rfl, ?_⟩
              rcases hkeyOk with rfl | ⟨rfl, hnr⟩
              · cases keyParamCls <;> first | exact .inl hkRel | exact hkRel
              · exact .inr ⟨ValRel.nonRef hnr hkRel, hkRel⟩
            | succ j3 => simp at hpj
      let frPark : Frame := { fr with work := [.located entry sp1 restSteps then_], pending := some ⟨.item, #[]⟩ }
      have hnotEff : ∀ c', then_ ≠ .effect c' := by
        cases hendk : sw.end_ with
        | load v sg pt => rw [hendk] at hthen; simp [WalkEnd.specThen] at hthen; subst hthen; intro _ h; cases h
        | store op vop pt =>
          rw [hendk] at hthen; unfold WalkEnd.specThen at hthen; dsimp only at hthen
          cases h1 : ({ fr with work := [] } : Frame).env[op.value]?.bind id <;> rw [h1] at hthen <;> simp at hthen
          subst hthen; intro _ h; cases h
        | ref v isM pt => rw [hendk] at hthen; simp [WalkEnd.specThen] at hthen; subst hthen; intro _ h; cases h
      have hqPark : QuietB (frPark :: rest) := by
        intro c hc'
        rcases List.mem_cons.mp hc' with rfl | hc''
        · refine ⟨by simp [frPark], ?_, by simp [frPark, hat.block]⟩
          have hbr := hinv.borrows
          have hss := hinv.sessions
          cases hth : then_ with
          | effect c' => exact absurd hth (hnotEff c')
          | _ =>
            clear hinv hat hq hnotEff hthen
            cases fr
            simp_all [frPark, frameCopies, workCopies, sessionsCopies]
        · exact hq c hc''
      have hecLoc : true = true → ErasedCapsRel P r' #[.ref (.host sp1 curSlot none), .int curSlot, kVal] := by
        intro _ idx av hidx hav
        have hclsEr : (((r'.params.find? (·.input == .param idx)).map (·.cls)).getD .erased == .erased) = true := by
          unfold isErasedCapParamP at hidx
          rw [hrfid, Option.bind_some, hfunc] at hidx
          simp only [hfk, isErasedCapParam, Bool.and_eq_true] at hidx
          exact hidx.1
        rw [hps] at hclsEr
        cases idx with
        | zero => simp at hclsEr
        | succ i1 =>
          cases i1 with
          | zero => simp at hclsEr
          | succ i2 =>
            cases i2 with
            | zero =>
              have hclsEr' : keyParamCls = .erased := by
                have h2 : (keyParamCls == .erased) = true := hclsEr
                exact beq_iff_eq.mp h2
              rcases hkeyOk with rfl | ⟨rfl, _⟩
              · rw [hclsEr'] at hkRel; cases kVal <;> simp [ValRel] at hkRel
              · cases hclsEr'
            | succ _ => simp at hav
      obtain ⟨e, hex, hm⟩ := hrun #[.ref (.host sp1 curSlot none), .int curSlot, kVal] #[] (frPark :: rest) hargsB hecLoc hqPark
      have hstepWalk : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
          ⟨{ fr with work := [.call entry.locate #[.ref (.host sp1 curSlot none), .int curSlot, kVal],
            .located entry sp1 restSteps then_] } :: rest⟩ s w := by
        unfold StepTo
        simp only [Sem.step, hat.block, expectSome_some, pure_bind, hwork, stepWork,
          hwalkEntry, hinv.body ▸ hfe, Frame.value, hkEnv]
        rfl
      refine ⟨e, ?_, hm⟩
      rcases hex with he | ⟨fr₀, s₀, w₀, m, s', w', hent, hsteps, hx⟩
      · refine ⟨_, s, w, .single hstepWalk, ?_⟩
        unfold StepExits
        simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, hfunc, hfk, go_map, go_bind, Fe.M.exec_bind, he]
      · have hstepCall : StepTo P (specHost regionLen creations) I
            ⟨{ fr with work := [.call entry.locate #[.ref (.host sp1 curSlot none), .int curSlot, kVal],
              .located entry sp1 restSteps then_] } :: rest⟩ s w
            ⟨fr₀ :: frPark :: rest⟩ s₀ w₀ := by
          unfold StepTo
          unfold EnterOk at hent
          simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, hfunc, hfk, frPark,
            go_map, go_bind, Fe.M.exec_bind, hent, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
        exact ⟨m, s', w', .step hstepWalk (.step hstepCall hsteps), hx⟩

end Fe.Link2
