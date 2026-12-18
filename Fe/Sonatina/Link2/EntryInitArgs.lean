import Fe.Sonatina.Link2.EntryRuntime
import Fe.Sonatina.H.MemoryFacts

/-!
# The deployment's entry template B3 (`CodeArgs` constructor argument decoding) + `rootProvider` init effects

Extends `EntryInit` (`initOk` / `initOk_deploy`, kept untouched) with `initOkFull` / `initOkFull_deploy`:
- supports `rootProvider` effects in `P.contract.init.effects` (reusing `EntryRuntime`'s `armEffectOk`/`armEffect_exec`);
- supports Template B3 (`P.contract.init.decode = some dec`): `block0` allocates a 1-field `CodeArgs` struct
  (`obj.alloc @layout`), optional non-payable guard (`guardNotClobber?`), code length check (`sym_size .`,
  `evm_code_size`, `lt`, empty revert), checked subtraction (`usubo`), storing `initLen` into field 0 (`obj.proj` +
  `obj.store`), calling `dec.decode` with `Class.obj` `CodeArgs` + `0` + `size - own`, extracting `argFields` via
  `takeExtracts`, and calling `P.contract.init.func` (or returning directly if `emptyBody`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection Object stepInst stepTerm bindVals evalOp
  ExecBody ExecBlocks ExecFunc BOut FOut MByte wordBytes)

/-! ## Checks -/

/-- `ty` is a 1-field struct whose single field is an integer, as `codeArgsValue` requires. -/
def codeArgsTyOk (P : Program) (ty : TypeId) : Bool :=
  match P.types[ty]? with
  | some info =>
    match oneField info with
    | some field =>
      match P.types[field]? with
      | some finfo => match finfo.kind with | .int .. => true | _ => false
      | none => false
    | none => false
  | none => false

/-- `f`'s body has no roots, its first input is `param 0` (not session-copied) into a value of capability type
    `capability _ target`, and no remaining input reads `param 0`: so `enter` materializing `param 0` from `{}`
    produces the exact same frame and state as pre-allocating cell 0 holding the value and passing `.ref (.cell 0 [])`. -/
def decMatOk (P : Program) (f : FuncId) : Option TypeId :=
  match P.funcs[f]?.bind (·.body?) with
  | some body =>
    if body.roots.isEmpty then
      match body.inputs.toList with
      | ⟨.param 0 _ false, .value v0⟩ :: rest =>
        if rest.all (fun inp => match inp.input with | .param i _ _ => i != 0 | .effect _ => true) then
          match body.values[v0]?.bind (fun vi => P.types[vi.ty]?) with
          | some tinfo =>
            match tinfo.kind with
            | .capability _ target => some target
            | _ => none
          | none => none
        else none
      | _ => none
    else none
  | none => none

/-- Full init plan check: no immutables (`codeSlotCount == 0`), every effect accepted by `armEffectOk`, and if `init`
    decodes constructor arguments then `dec.inputTy` satisfies `codeArgsTyOk`. -/
def initPlanOkFull (P : Program) : Bool :=
  P.contract.codeSlotCount == 0 &&
  P.contract.init.effects.toList.all (armEffectOk P) &&
  match P.contract.init.decode with
  | none => true
  | some dec => codeArgsTyOk P dec.inputTy

/-- One U argument `o` of the user init call against `rInit.params`: decoded field `init.argFields[j]` from `ex`, or a
    storage/transient contract-field effect from `init.effects`. -/
def initArgOk (P : Program) (ex : List (Nat × Nat × Class)) (p : ParamRec) (o : Fe.Sonatina.Operand) : Bool :=
  match p.input with
  | .param j =>
    P.contract.init.decode.isSome &&
    match P.contract.init.argFields[j]? with
    | some fieldIdx =>
      match ex.find? (·.1 == fieldIdx) with
      | some (_, v, c) => decide (p.cls = c) && o == .var v
      | none => false
    | none => false
  | .effect q =>
    match P.contract.init.effects.find? (·.provider == q) with
    | some e =>
      match effectSlot? P e with
      | some (sp, a) => decide (p.cls = .stateRef sp) && o == .imm 256 a
      | none => false
    | none => false

def initArgsOk (P : Program) (ex : List (Nat × Nat × Class)) : List ParamRec → List Fe.Sonatina.Operand → Bool
  | [], [] => true
  | p :: ps, o :: os => initArgOk P ex p o && initArgsOk P ex ps os
  | _, _ => false

/-- The call `call g os` of `P.contract.init.func` with decoded fields `ex` and init effects. -/
def initCallOk (P : Program) (M : HModule) (fns : List FnRec) (ex : List (Nat × Nat × Class))
    (g : String) (os : List Fe.Sonatina.Operand) (used : Nat := 0) : Bool :=
  match recOf fns g with
  | some r =>
    let arity := if P.contract.init.decode.isSome then P.contract.init.argFields.size else 0
    let fs := closureP P M fns r
    let B := computeBudgets P M fs
    decide (r.func? = some P.contract.init.func) && r.arity == arity &&
      initArgsOk P ex r.params os && r.ret == .erased &&
      (List.range arity).all (fun i => !isErasedCapParamP P r i) &&
      decide (used + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget) && checkFnsB B P M fs
  | none => false

/-- The tail of the init ABI block: either `return` (when `emptyBody` and 0 init args) or `call g os; return`. -/
def initTailOk (P : Program) (M : HModule) (fns : List FnRec) (ex : List (Nat × Nat × Class))
    (stmts : List HStmt) (term : HTerm) (used : Nat := 0) : Option Bool :=
  match stmts, term with
  | [], .base (.ret []) =>
    if emptyBody P P.contract.init.func && (!P.contract.init.decode.isSome || P.contract.init.argFields.isEmpty) then
      some false
    else none
  | [⟨[], .base (.call g os)⟩], .base (.ret []) =>
    if initCallOk P M fns ex g os used then some true else none
  | _, _ => none

/-- Prologue with a single `v0 = obj.alloc (.struct layout); jump b`. -/
def prologueAlloc? (f : HFunc) : Option (Nat × String × Nat) :=
  match f.blocks.head? with
  | some ⟨_, [], [⟨[(v0, _)], .objAlloc (.struct layout)⟩], .base (.jump b)⟩ => some (v0, layout, b)
  | _ => none

/-- Non-payable guard at block `b` that does not clobber `v0`. -/
def guardNotClobber? (f : HFunc) (b v0 : Nat) : Option Nat :=
  match f.block? b with
  | some ⟨_, [], [⟨[(x, _)], .base (.evm .callValue [])⟩, ⟨[(y, _)], .base (.cmp .eq (.var x') (.imm 256 0))⟩,
      ⟨[(z, _)], .base (.isZero (.var y'))⟩], .base (.br (.var z') bR bC)⟩ =>
    if x' = x ∧ y' = y ∧ z' = z ∧ x ≠ v0 ∧ y ≠ v0 ∧ z ≠ v0 ∧ revertEmpty f bR = true then some bC else none
  | _ => none

/-- Non-decoding init ABI check (supports both `contractField` and `rootProvider` effects). -/
def initAbiNoDec? (P : Program) (M : HModule) (fns : List FnRec) (abi : String) : Option Bool :=
  (M.func? abi).bind fun f =>
  (entryStart? f P.contract.init.payable).bind fun bC =>
  match f.block? bC with
  | some ⟨_, [], stmts, term⟩ => initTailOk P M fns [] stmts term
  | _ => none

/-- The expected `Class` of `CodeArgs` (`{ offset: u256 }`). -/
abbrev codeArgsClass : Class := .agg (.cons (.word 256 false) .nil)

/-- Decoding init ABI check (Template B3) up to the decoded fields: `tail` checks the rest of the block that decodes, from
    the function, the fields it extracts, the statements and the terminator left, and the heap budget the decoder uses. -/
def initAbiArgsWith? {α : Type} (P : Program) (M : HModule) (fns : List FnRec) (abi : String) (dec : InitDecode)
    (tail : HFunc → List (Nat × Nat × Class) → List HStmt → HTerm → Nat → Option α) : Option α :=
  (M.func? abi).bind fun f =>
  (prologueAlloc? f).bind fun (v0, layout, b1) =>
  if M.structs.lookup layout == some [.int 256] then
    let bLen? := if P.contract.init.payable then some b1 else guardNotClobber? f b1 v0
    bLen?.bind fun bLen =>
    match f.block? bLen with
    | some ⟨_, [], [⟨[(v5, _)], .base (.symSize ".")⟩, ⟨[(v6, _)], .base (.evm .codeSize [])⟩,
        ⟨[(v7, _)], .base (.cmp .lt (.var v6') (.var v5'))⟩], .base (.br (.var v7') bRev bSub)⟩ =>
      if v6' = v6 ∧ v5' = v5 ∧ v7' = v7 ∧ v5 ≠ v0 ∧ v6 ≠ v0 ∧ v7 ≠ v0 ∧ v6 ≠ v5 ∧ v7 ≠ v5 ∧ v7 ≠ v6 ∧
          revertEmpty f bRev = true then
        match f.block? bSub with
        | some ⟨_, [], [⟨[(v10, _), (v11, _)], .base (.ovf .usubo (.var v6'') (.var v5''))⟩],
            .base (.br (.var v11') _bPan bDec)⟩ =>
          if v6'' = v6 ∧ v5'' = v5 ∧ v11' = v11 ∧ v10 ≠ v0 ∧ v10 ≠ v5 ∧ v11 ≠ v0 ∧ v11 ≠ v5 ∧ v11 ≠ v10 then
            match f.block? bDec with
            | some ⟨_, [],
                ⟨[(v15, _)], .objProj (.struct layout') (.var v0') [.imm 256 0]⟩ ::
                ⟨[], .objStore (.int 256) (.var v15') (.var v5''')⟩ ::
                ⟨[(vMsg, _)], .base (.call gDec [.var v0'', .imm 256 0, .var v10'])⟩ :: rest, term⟩ =>
              if layout' = layout ∧ v0' = v0 ∧ v15' = v15 ∧ v5''' = v5 ∧ v0'' = v0 ∧ v10' = v10 ∧
                  v15 ≠ v0 ∧ v15 ≠ v5 ∧ v15 ≠ v10 then
                match recOf fns gDec with
                | some rDec =>
                  match rDec.ret with
                  | .agg cs =>
                    let fsDec := closureP P M fns rDec
                    let BDec := computeBudgets P M fsDec
                    if rDec.func? = some dec.decode ∧ rDec.arity = 3 ∧
                        rDec.params = [⟨.param 0, .obj codeArgsClass⟩, ⟨.param 1, .word 256 false⟩,
                          ⟨.param 2, .word 256 false⟩] ∧
                        (decMatOk P dec.decode).isSome ∧
                        budgetOf BDec rDec.symbol < Fe.Sonatina.H.heapBudget ∧
                        checkFnsB BDec P M fsDec = true ∧
                        P.contract.init.argFields.toList.all (fun field => (cs.get? field).isSome) = true then
                      (takeExtracts none vMsg cs [] rest).bind fun (ex, rest') =>
                        tail f ex rest' term (budgetOf BDec rDec.symbol)
                    else none
                  | _ => none
                | none => none
              else none
            | _ => none
          else none
        | _ => none
      else none
    | _ => none
  else none

/-- Decoding init ABI check (Template B3): the tail calls the user init and returns (`initTailOk`). -/
def initAbiArgs? (P : Program) (M : HModule) (fns : List FnRec) (abi : String) (dec : InitDecode) : Option Bool :=
  initAbiArgsWith? P M fns abi dec fun _ ex stmts term used => initTailOk P M fns ex stmts term used

/-- Full init ABI check (B2 + B3 + `rootProvider` effects). -/
def initAbiFull? (P : Program) (M : HModule) (fns : List FnRec) (abi : String) : Option Bool :=
  match P.contract.init.decode with
  | none => initAbiNoDec? P M fns abi
  | some dec => initAbiArgs? P M fns abi dec

/-- Full init section check: B1 root + `initAbiFull?` + `initPlanOkFull`. -/
def initOkFull (P : Program) (M : HModule) (entry : String) (fns : List FnRec) : Bool :=
  initPlanOkFull P &&
    match (M.func? entry).bind initRoot? with
    | some (abi, _) =>
      synthOk fns entry .initRoot &&
      match initAbiFull? P M fns abi with
      | some user => synthOk fns abi (.initAbi user)
      | none => false
    | none => false

/-! ## Soundness -/

section Sound

variable {ρ σ : Type}

/-- The spec's init body (without immutable serialization, which is empty when `codeSlotCount == 0`). -/
def initBodyFull (P : Program) (host : Fe.Host.Host ρ σ) : InterpM ρ σ Unit := do
  let plan := P.contract.init
  payGuard plan.payable host
  let args ← match plan.decode with
    | none => pure #[]
    | some dec => do
      let own ← liftHost (host.ctx .currentCodeRegionLen)
      let size ← liftHost (host.ctx .codeSize)
      if size < own then liftHost (Fe.M.revert ByteArray.empty)
      let input ← codeArgsValue P dec.inputTy own
      let .agg fields ← callFunc P host dec.decode #[input, .int 0, .int (size - own)]
        | malformed "decoded constructor arguments are no tuple"
      plan.argFields.mapM fun field =>
        expectSome s!"init: no field {field} of the decoded arguments" fields[field]?
  let effects ← entryEffects P host plan.effects
  let _ ← callFunc P host plan.func args effects
  pure ()

private theorem initEffect_entryEffect {P : Program} {host : Fe.Host.Host ρ σ} {e : EntryEffect}
    (he : armEffectOk P e = true) :
    ((match e.source with
      | .contractField index => do
        let field ← expectSome s!"no contract field {index}" P.contract.fields[index]?
        if field.space == .code then
          let cell ← newCell field.ty (some (← zeroValue P (P.types.size + 1) field.ty))
          pure ((e.provider, Ref.cell cell []), some (field, cell))
        else pure ((e.provider, ← fieldRef P host index), none)
      | _ => do
        let given ← expectSome "an entry effect" (← entryEffects P host #[e])[0]?
        pure (given, none)) : InterpM ρ σ ((Nat × Ref) × Option (ContractField × Nat))) =
    (do
      let b ← (match e.source with
        | .contractField field => do
          let rf ← fieldRef P host field
          pure (e.provider, rf)
        | .rootProvider => do
          let v ← emptyValue P (P.types.size + 1) e.ty
          let c ← newCell e.ty (some v)
          pure (e.provider, Ref.cell c [])
        | .usesParam _ => malformed s!"entry effect of provider {e.provider}")
      pure (b, none)) := by
  unfold armEffectOk at he
  cases hs : e.source with
  | contractField index =>
    rw [hs] at he
    obtain ⟨⟨sp, a⟩, hfs⟩ := Option.isSome_iff_exists.mp he
    unfold fieldSlot? at hfs
    cases hf : P.contract.fields[index]? with
    | none => simp [hf] at hfs
    | some field =>
      simp only [hf, Option.bind_some] at hfs
      split at hfs
      · next hc =>
        have hnc : field.space ≠ .code := by
          rcases hc.1 with h1 | h1 <;> simp [h1]
        simp [hf, expectSome_some, hnc]
      · cases hfs
  | rootProvider =>
    simp only [entryEffects, Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, hs,
      map_eq_pure_bind, bind_assoc, pure_bind]
    rfl
  | usesParam _ => simp [hs] at he

private theorem array_mapM_pair_none {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type}
    {f : α → m (β × Option γ)} {g : α → m β} {xs : Array α}
    (h : ∀ x ∈ xs, f x = (do let b ← g x; pure (b, none))) :
    xs.mapM f = (do let bs ← xs.mapM g; pure (bs.map (·, none))) := by
  obtain ⟨l⟩ := xs
  simp only [Array.mapM_eq_mapM_toList]
  have hgo : ∀ l : List α, (∀ x ∈ l, f x = (do let b ← g x; pure (b, none))) →
      l.mapM f = (do let bs ← l.mapM g; pure (bs.map (·, none))) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hl
      rw [List.mapM_cons, hl x List.mem_cons_self, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
      simp [List.mapM_cons]
  rw [hgo l (fun x hx => h x (by simpa using hx))]
  simp

private theorem filterMap_pair_none {α β : Type} (xs : Array α) :
    (xs.map (fun x => (x, (none : Option β)))).filterMap (·.2) = #[] := by
  cases xs with
  | mk l =>
    simp

theorem initEntry_full_eq {P : Program} (hp : initPlanOkFull P = true) (host : Fe.Host.Host ρ σ) :
    initEntry P host = (do initBodyFull P host; pure ByteArray.empty) := by
  simp only [initPlanOkFull, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
  obtain ⟨⟨hcsc, heffs⟩, _⟩ := hp
  have hforM : ∀ (effs : Array (Nat × Ref)) (F : ContractField × Nat → InterpM ρ σ PUnit),
      ((effs.map (fun x => (x, (none : Option (ContractField × Nat))))).filterMap (·.2)).forM F = pure ⟨⟩ := by
    intro effs F
    rw [filterMap_pair_none]
    simp [Array.forM, Array.foldlM]
  have hfst : ∀ (effs : Array (Nat × Ref)),
      (effs.map (fun x => (x, (none : Option (ContractField × Nat))))).map (·.1) = effs := by
    intro ⟨l⟩; simp [List.map_map, Function.comp_def]
  have hmap : P.contract.init.effects.mapM (fun effect =>
      match effect.source with
      | .contractField index => do
        let field ← expectSome s!"no contract field {index}" P.contract.fields[index]?
        if field.space == .code then
          let cell ← newCell field.ty (some (← zeroValue P (P.types.size + 1) field.ty))
          pure ((effect.provider, Ref.cell cell []), some (field, cell))
        else pure ((effect.provider, ← fieldRef P host index), none)
      | _ => do
        let given ← expectSome "an entry effect" (← entryEffects P host #[effect])[0]?
        pure (given, none)) =
      (do let effs ← entryEffects P host P.contract.init.effects; pure (effs.map (·, none))) := by
    unfold entryEffects
    exact array_mapM_pair_none (fun e he =>
      initEffect_entryEffect (host := host) (heffs e (Array.mem_toList_iff.mpr he)))
  have htail : ∀ args : Array Value,
      ((do
        let effects ← P.contract.init.effects.mapM fun effect =>
          match effect.source with
          | .contractField index => do
            let field ← expectSome s!"no contract field {index}" P.contract.fields[index]?
            if field.space == .code then
              let cell ← newCell field.ty (some (← zeroValue P (P.types.size + 1) field.ty))
              pure ((effect.provider, Ref.cell cell []), some (field, cell))
            else pure ((effect.provider, ← fieldRef P host index), none)
          | _ => do
            let given ← expectSome "an entry effect" (← entryEffects P host #[effect])[0]?
            pure (given, none)
        let _ ← callFunc P host P.contract.init.func args (effects.map (·.1))
        (effects.filterMap (·.2)).forM fun (field, cell) => do
          storeBytes P host (P.types.size + 1) (0 + field.slot.val.toNat * 32) field.ty
            (← readCell cell [])
        pure ByteArray.empty) : InterpM ρ σ ByteArray) =
      (do
        let effects ← entryEffects P host P.contract.init.effects
        let _ ← callFunc P host P.contract.init.func args effects
        pure ByteArray.empty) := by
    intro args
    rw [hmap]
    simp only [bind_assoc, pure_bind, hfst, hforM]
  have htailR : ∀ args : Array Value,
      ((do
        let effects ← P.contract.init.effects.mapM fun effect =>
          match effect.source with
          | .contractField index => do
            let field ← expectSome s!"no contract field {index}" P.contract.fields[index]?
            if field.space == .code then
              let cell ← newCell field.ty (some (← zeroValue P (P.types.size + 1) field.ty))
              pure ((effect.provider, Ref.cell cell []), some (field, cell))
            else pure ((effect.provider, ← fieldRef P host index), none)
          | _ => do
            let given ← expectSome "an entry effect" (← entryEffects P host #[effect])[0]?
            pure (given, none)
        let _ ← callFunc P host P.contract.init.func args (effects.map (·.1))
        (effects.filterMap (·.2)).forM fun (field, cell) => do
          storeBytes P host (P.types.size + 1) (0 + field.slot.val.toNat * 32) field.ty
            (← readCell cell [])
        pure ByteArray.empty) : InterpM ρ σ ByteArray) =
      ((do
        let effects ← entryEffects P host P.contract.init.effects
        let _ ← callFunc P host P.contract.init.func args effects
        pure ()) >>= fun _ => pure ByteArray.empty) := by
    intro args
    rw [htail args]
    simp only [bind_assoc, pure_bind]
  have hdecEq : ∀ (d : Option InitDecode),
      (match d with
        | none =>
          (do
            let effects ← P.contract.init.effects.mapM fun effect =>
              match effect.source with
              | .contractField index => do
                let field ← expectSome s!"no contract field {index}" P.contract.fields[index]?
                if field.space == .code then
                  let cell ← newCell field.ty (some (← zeroValue P (P.types.size + 1) field.ty))
                  pure ((effect.provider, Ref.cell cell []), some (field, cell))
                else pure ((effect.provider, ← fieldRef P host index), none)
              | _ => do
                let given ← expectSome "an entry effect" (← entryEffects P host #[effect])[0]?
                pure (given, none)
            let _ ← callFunc P host P.contract.init.func #[] (effects.map (·.1))
            (effects.filterMap (·.2)).forM fun (field, cell) => do
              storeBytes P host (P.types.size + 1) (0 + field.slot.val.toNat * 32) field.ty
                (← readCell cell [])
            pure ByteArray.empty)
        | some decode => do
          let own ← liftHost (host.ctx .currentCodeRegionLen)
          let size ← liftHost (host.ctx .codeSize)
          if size < own then liftHost (Fe.M.revert ByteArray.empty)
          let input ← codeArgsValue P decode.inputTy own
          let .agg fields ← callFunc P host decode.decode #[input, .int 0, .int (size - own)]
            | malformed "decoded constructor arguments are no tuple"
          let args ← P.contract.init.argFields.mapM fun field =>
            expectSome s!"init: no field {field} of the decoded arguments" fields[field]?
          let effects ← P.contract.init.effects.mapM fun effect =>
            match effect.source with
            | .contractField index => do
              let field ← expectSome s!"no contract field {index}" P.contract.fields[index]?
              if field.space == .code then
                let cell ← newCell field.ty (some (← zeroValue P (P.types.size + 1) field.ty))
                pure ((effect.provider, Ref.cell cell []), some (field, cell))
              else pure ((effect.provider, ← fieldRef P host index), none)
            | _ => do
              let given ← expectSome "an entry effect" (← entryEffects P host #[effect])[0]?
              pure (given, none)
          let _ ← callFunc P host P.contract.init.func args (effects.map (·.1))
          (effects.filterMap (·.2)).forM fun (field, cell) => do
            storeBytes P host (P.types.size + 1) (0 + field.slot.val.toNat * 32) field.ty
              (← readCell cell [])
          pure ByteArray.empty) =
      ((match d with
        | none => do
          let effects ← entryEffects P host P.contract.init.effects
          let _ ← callFunc P host P.contract.init.func #[] effects
          pure ()
        | some decode => do
          let own ← liftHost (host.ctx .currentCodeRegionLen)
          let size ← liftHost (host.ctx .codeSize)
          if size < own then liftHost (Fe.M.revert ByteArray.empty)
          let input ← codeArgsValue P decode.inputTy own
          let .agg fields ← callFunc P host decode.decode #[input, .int 0, .int (size - own)]
            | malformed "decoded constructor arguments are no tuple"
          let args ← P.contract.init.argFields.mapM fun field =>
            expectSome s!"init: no field {field} of the decoded arguments" fields[field]?
          let effects ← entryEffects P host P.contract.init.effects
          let _ ← callFunc P host P.contract.init.func args effects
          pure ()) >>= fun _ => pure ByteArray.empty) := by
    intro d
    cases d with
    | none => exact htailR #[]
    | some decode =>
      dsimp only
      rw [bind_assoc]; congr 1; funext own
      rw [bind_assoc]; congr 1; funext size
      split
      · rw [bind_assoc]; congr 1; funext _
        rw [bind_assoc]; congr 1; funext input
        rw [bind_assoc]; congr 1; funext v
        cases v with
        | agg fields => rw [bind_assoc]; apply congrArg (Bind.bind _); funext args; exact htailR args
        | _ => rfl
      · rw [bind_assoc]; congr 1; funext input
        rw [bind_assoc]; congr 1; funext v
        cases v with
        | agg fields => rw [bind_assoc]; apply congrArg (Bind.bind _); funext args; exact htailR args
        | _ => rfl
  unfold initEntry initBodyFull payGuard
  dsimp only
  simp only [hcsc, Nat.zero_mul, gt_iff_lt, Nat.lt_irrefl, ite_false, pure_bind]
  cases P.contract.init.payable with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [bind_assoc]
    congr 1; funext _
    exact hdecEq P.contract.init.decode
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact hdecEq P.contract.init.decode

/-- `codeArgsValue` on a `codeArgsTyOk` type always returns `.agg #[.int own]` without changing state or world. -/
theorem codeArgsValue_eq {P : Program} {ty : TypeId} (hok : codeArgsTyOk P ty = true)
    (own : Nat) : (codeArgsValue P ty own : InterpM ρ σ Value) = pure (.agg #[.int own]) := by
  unfold codeArgsTyOk at hok
  unfold codeArgsValue
  cases hti : P.types[ty]? with
  | none => simp [hti] at hok
  | some info =>
    simp only [hti] at hok
    rw [Fold.typeInfo_eq hti, pure_bind]
    cases hof : oneField info with
    | none => simp [hof] at hok
    | some field =>
      simp only [hof] at hok
      cases hfi : P.types[field]? with
      | none => simp [hfi] at hok
      | some finfo =>
        simp only [hfi] at hok
        dsimp only
        rw [Fold.typeInfo_eq hfi, pure_bind]
        cases hfk : finfo.kind <;> simp [hfk] at hok ⊢

private theorem list_foldlM_congr {m : Type → Type} [Monad m] {α β : Type}
    {f g : β → α → m β} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∀ b, f b x = g b x) → ∀ b, xs.foldlM f b = xs.foldlM g b
  | [], _, _ => rfl
  | x :: xs, h, b => by
    simp only [List.foldlM_cons, h x List.mem_cons_self]
    apply congrArg (Bind.bind _)
    funext b'
    exact list_foldlM_congr (fun y hy => h y (List.mem_cons_of_mem _ hy)) b'

theorem enter_materialize_param0 {P : Program} {f : FuncId} {target : TypeId}
    (hmat : decMatOk P f = some target) (host : Fe.Host.Host ρ σ) (own : Nat) (a1 a2 : Value) :
    ((enter P host f #[.agg #[.int own], a1, a2] #[]).run {} : ExceptT SpecError (Fe.M ρ σ) (Frame × InterpState)) =
    ((enter P host f #[.ref (.cell 0 []), a1, a2] #[]).run
      { cells := #[some (.agg #[.int own])], tys := #[target] }) := by
  unfold decMatOk at hmat
  cases hfn : P.funcs[f]? with
  | none => simp [hfn] at hmat
  | some func =>
    simp only [hfn, Option.bind_some] at hmat
    cases hbd : func.body? with
    | none => simp [hbd] at hmat
    | some body =>
      simp only [hbd] at hmat
      obtain ⟨owner, proj, dimpl, res, hfk⟩ := body?_some hbd
      cases hr : body.roots.isEmpty with
      | false => simp [hr] at hmat
      | true =>
        simp only [hr, ↓reduceIte] at hmat
        cases hin : body.inputs.toList with
        | nil => simp [hin] at hmat
        | cons i0 rest =>
          rw [hin] at hmat
          cases i0 with
          | mk inp0 tgt0 =>
            cases inp0 <;> try (simp at hmat)
            case param idx0 sp0 sc0 =>
              by_cases h0 : idx0 = 0
              · subst h0
                cases sc0 with
                | true => simp at hmat
                | false =>
                  cases tgt0 <;> try (simp at hmat)
                  case value v0 =>
                    split at hmat
                    · rename_i tinfo hbt
                      obtain ⟨hrestAll, hkind⟩ := hmat
                      obtain ⟨vi, hvi, hti⟩ := Option.bind_eq_some_iff.mp hbt
                      cases htk : tinfo.kind <;> simp [htk] at hkind
                      case capability ckind target' =>
                            subst target'
                            have hrEmpty : body.roots = #[] := Array.isEmpty_iff.mp hr
                            unfold enter
                            simp only [hfn, expectSome_some, hfk, pure_bind]
                            have hszA : (#[Value.agg #[Value.int own], a1, a2] : Array Value).size = 3 := rfl
                            have hszB : (#[Value.ref (Ref.cell 0 []), a1, a2] : Array Value).size = 3 := rfl
                            simp only [hszA, hszB]
                            have hmal : ∀ (msg : String) {α β : Type} (k : α → InterpM ρ σ β) (s : InterpState),
                                ((malformed msg >>= k : InterpM ρ σ β).run s) = throw (.malformed msg) := by
                              intro msg α β k s
                              rw [StateT.run_bind]
                              have hth : ∀ (e : SpecError) (f : α × InterpState → ExceptT SpecError (Fe.M ρ σ) (β × InterpState)),
                                  ((throw e : ExceptT SpecError (Fe.M ρ σ) (α × InterpState)) >>= f) = throw e := by
                                intro e f
                                change ExceptT.mk (pure (.error e) >>= ExceptT.bindCont f) = ExceptT.mk (pure (.error e))
                                rw [pure_bind]; rfl
                              exact hth (.malformed msg) _
                            by_cases hpc : (body.paramCount != 3) = true
                            · simp only [hpc, ↓reduceIte, hmal]
                            · have hpcf : (body.paramCount != 3) = false := Bool.eq_false_iff.mpr hpc
                              simp only [hpcf, Bool.false_eq_true, ↓reduceIte, hrEmpty, Array.mapM_empty, pure_bind]
                              set fr0 : Frame := {
                                func := f, body := body, block := body.entry, stmt := 0,
                                env := Array.replicate body.values.size none, roots := #[], borrows := #[],
                                pending := none, sessions := #[], flags := (body.drops.map (·.flags)).getD #[] }
                              have hflags : (∃ fr1 : Frame, fr1.body = body ∧ ∀ s : InterpState,
                                  ((fr0.applyFlags (.blockStart body.entry) : InterpM ρ σ Frame).run s) = pure (fr1, s)) ∨
                                (∃ err : SpecError, ∀ s : InterpState,
                                  ((fr0.applyFlags (.blockStart body.entry) : InterpM ρ σ Frame).run s) = throw err) := by
                                unfold Frame.applyFlags
                                cases hd : body.drops with
                                | none => exact .inl ⟨fr0, rfl, fun _ => rfl⟩
                                | some d =>
                                  have hdet : ∀ (l : List FlagUpdate) (fl : Array Bool),
                                      (∃ fl', ∀ s : InterpState,
                                        ((l.foldlM (init := fl) fun flags update =>
                                          if update.«at» == DropPoint.blockStart body.entry then
                                            if h : update.flag < flags.size then pure (flags.set update.flag update.initialized h)
                                            else malformed s!"no drop flag {update.flag}"
                                          else pure flags : InterpM ρ σ (Array Bool)).run s) = pure (fl', s)) ∨
                                      (∃ err : SpecError, ∀ s : InterpState,
                                        ((l.foldlM (init := fl) fun flags update =>
                                          if update.«at» == DropPoint.blockStart body.entry then
                                            if h : update.flag < flags.size then pure (flags.set update.flag update.initialized h)
                                            else malformed s!"no drop flag {update.flag}"
                                          else pure flags : InterpM ρ σ (Array Bool)).run s) = throw err) := by
                                    intro l; induction l with
                                    | nil => intro fl; exact .inl ⟨fl, fun _ => rfl⟩
                                    | cons u us ih =>
                                      intro fl
                                      by_cases hat : (u.«at» == DropPoint.blockStart body.entry) = true
                                      · by_cases hlt : u.flag < fl.size
                                        · rcases ih (fl.set u.flag u.initialized hlt) with ⟨fl', hf'⟩ | ⟨err, herr⟩
                                          · exact .inl ⟨fl', fun s => by simp only [List.foldlM_cons, hat, ↓reduceIte, hlt, ↓reduceDIte, pure_bind]; exact hf' s⟩
                                          · exact .inr ⟨err, fun s => by simp only [List.foldlM_cons, hat, ↓reduceIte, hlt, ↓reduceDIte, pure_bind]; exact herr s⟩
                                        · exact .inr ⟨.malformed s!"no drop flag {u.flag}", fun s => by
                                            simp only [List.foldlM_cons, hat, ↓reduceIte, hlt, ↓reduceDIte, StateT.run_bind]; rfl⟩
                                      · have hatf : (u.«at» == DropPoint.blockStart body.entry) = false := Bool.eq_false_iff.mpr hat
                                        rcases ih fl with ⟨fl', hf'⟩ | ⟨err, herr⟩
                                        · exact .inl ⟨fl', fun s => by simp only [List.foldlM_cons, hatf, Bool.false_eq_true, ↓reduceIte, pure_bind]; exact hf' s⟩
                                        · exact .inr ⟨err, fun s => by simp only [List.foldlM_cons, hatf, Bool.false_eq_true, ↓reduceIte, pure_bind]; exact herr s⟩
                                  rcases hdet d.updates.toList fr0.flags with ⟨fl', hf'⟩ | ⟨err, herr⟩
                                  · refine .inl ⟨{ fr0 with flags := fl' }, rfl, fun s => ?_⟩
                                    rw [StateT.run_bind, ← Array.foldlM_toList, hf' s, pure_bind]; rfl
                                  · refine .inr ⟨err, fun s => ?_⟩
                                    rw [StateT.run_bind, ← Array.foldlM_toList, herr s]; rfl
                              rcases hflags with ⟨fr1, hfr1B, hfl⟩ | ⟨err, herr⟩
                              · rw [StateT.run_bind, hfl {}, pure_bind, StateT.run_bind, hfl _, pure_bind]
                                rw [← Array.foldlM_toList, ← Array.foldlM_toList, hin]
                                simp only [List.foldlM_cons]
                                rw [StateT.run_bind, StateT.run_bind]
                                have hvty : (fr1.valueTy v0 : InterpM ρ σ TypeId) = pure vi.ty := by
                                  simp [Frame.valueTy, hfr1B, hvi, expectSome_some]
                                have hmatA : ((materialize P vi.ty (.agg #[.int own]) : InterpM ρ σ Value).run {}) =
                                    pure (.ref (.cell 0 []), { cells := #[some (.agg #[.int own])], tys := #[target] }) := by
                                  unfold materialize
                                  rw [Fold.typeInfo_eq hti, pure_bind, htk]
                                  unfold newCell
                                  simp only [getThe, MonadStateOf.get, set, MonadStateOf.set, StateT.run]
                                  rfl
                                have hmatB : ((materialize P vi.ty (.ref (.cell 0 [])) : InterpM ρ σ Value).run
                                    { cells := #[some (.agg #[.int own])], tys := #[target] }) =
                                    pure (.ref (.cell 0 []), { cells := #[some (.agg #[.int own])], tys := #[target] }) := by
                                  unfold materialize
                                  rw [Fold.typeInfo_eq hti, pure_bind, htk]
                                  rfl
                                simp only [hvty, StateT.run_pure, pure_bind,
                                  show (#[Value.agg #[Value.int own], a1, a2] : Array Value)[0]? = some (.agg #[.int own]) from rfl,
                                  show (#[Value.ref (Ref.cell 0 []), a1, a2] : Array Value)[0]? = some (.ref (.cell 0 [])) from rfl,
                                  expectSome_some, StateT.run_bind, hmatA, hmatB]
                                apply congrArg (Bind.bind _); funext ⟨fr2, s2⟩
                                dsimp only
                                apply congrFun (congrArg StateT.run _) s2
                                apply list_foldlM_congr
                                intro inp hinp fr'
                                have hne := hrestAll inp hinp
                                cases hi : inp.input with
                                | effect _ => rfl
                                | param idx _ _ =>
                                  rw [hi] at hne
                                  have hidx : idx ≠ 0 := by simpa using hne
                                  have harg : (#[Value.agg #[Value.int own], a1, a2] : Array Value)[idx]? =
                                      (#[Value.ref (Ref.cell 0 []), a1, a2] : Array Value)[idx]? := by
                                    cases idx with
                                    | zero => exact absurd rfl hidx
                                    | succ k => cases k <;> rfl
                                  simp only [harg]
                              · rw [StateT.run_bind, herr {}, StateT.run_bind, herr _]
                                have hth : ∀ (f : Frame × InterpState → ExceptT SpecError (Fe.M ρ σ) (Frame × InterpState)),
                                    ((throw err : ExceptT SpecError (Fe.M ρ σ) (Frame × InterpState)) >>= f) = throw err := by
                                  intro f
                                  change ExceptT.mk (pure (.error err) >>= ExceptT.bindCont f) = ExceptT.mk (pure (.error err))
                                  rw [pure_bind]; rfl
                                rw [hth, hth]
                    · exact absurd hmat.2 (by simp)
              · cases idx0 with
                | zero => exact absurd rfl h0
                | succ _ => simp at hmat

/-- `callFunc` of `dec.decode` from `{}` with `.agg #[.int own]` equals `callFunc` from `s₁` with `.ref (.cell 0 [])`. -/
theorem callFunc_materialize_param0 {P : Program} {f : FuncId} {target : TypeId}
    (hmat : decMatOk P f = some target) (host : Fe.Host.Host ρ σ) (own : Nat) (a1 a2 : Value) :
    ((callFunc P host f #[.agg #[.int own], a1, a2] #[]).run {} : ExceptT SpecError (Fe.M ρ σ) (Value × InterpState)) =
    ((callFunc P host f #[.ref (.cell 0 []), a1, a2] #[]).run
      { cells := #[some (.agg #[.int own])], tys := #[target] }) := by
  unfold callFunc
  rw [StateT.run_bind, StateT.run_bind, enter_materialize_param0 hmat host own a1 a2]

/-- Running `entryEffects P host effects` when every effect satisfies `armEffectOk P`. -/
theorem initEffects_exec {P : Program} {effects : Array EntryEffect}
    (he : effects.toList.all (armEffectOk P) = true) {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} (s : InterpState) (w : World) :
    ∃ effs s',
      (((entryEffects P (specHost regionLen creations) effects).run s).run).exec I w =
        some (.ok (.ok (effs, s'), w)) ∧
      CellsKeep s.cells.size s s' ∧
      EffectsOk effs ∧
      ∀ q e, effects.find? (·.provider == q) = some e →
        ∃ rf, (effs.find? (·.1 == q)).map (·.2) = some rf ∧ EffectRefRel I P e rf :=
  entryEffects_exec (fun e h => by simp [recvEffectOk, List.all_eq_true.mp he e h]) s w

/-- `initArgsOk` gives `ArgsRel` for calling `P.contract.init.func` given extracted args and `initEffects_exec`. -/
private theorem initArgsOk_rel {I : ExecutionEnv} {P : Program} {W : W} {s : InterpState} {env : HEnv}
    {ex : List (Nat × Nat × Class)} {fields : Array Value} {args : Array Value} {effs : Array (Nat × Ref)}
    {ps : List ParamRec} {os : List Fe.Sonatina.Operand} {vs : List Fe.Sonatina.H.Val}
    (hok : initArgsOk P ex ps os = true)
    (heval : os.mapM (evalOp env) = some vs)
    (hex : ∀ fIdx v c, ex.find? (·.1 == fIdx) = some (fIdx, v, c) →
      ∃ fv hv, fields[fIdx]? = some fv ∧ env[v]? = some hv ∧ ValRel W s c fv (some hv))
    (hargs : P.contract.init.decode.isSome →
      ∀ (j fIdx : Nat), P.contract.init.argFields[j]? = some fIdx → args[j]? = fields[fIdx]?)
    (heff : ∀ q e, P.contract.init.effects.find? (·.provider == q) = some e →
      ∃ rf, (effs.find? (·.1 == q)).map (·.2) = some rf ∧ EffectRefRel I P e rf) :
    List.Forall₂ (InputRel W s args effs) ps vs := by
  induction ps generalizing os vs with
  | nil =>
    cases os with
    | nil => simp at heval; subst heval; exact .nil
    | cons _ _ => simp [initArgsOk] at hok
  | cons p ps ih =>
    cases os with
    | nil => simp [initArgsOk] at hok
    | cons o os =>
      simp only [initArgsOk, Bool.and_eq_true] at hok
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at heval
      obtain ⟨v, hv, vs', hvs', rfl⟩ := heval
      refine .cons ?_ (ih hok.2 hvs')
      have hp := hok.1
      unfold initArgOk at hp
      unfold InputRel
      cases hi : p.input with
      | param j =>
        rw [hi] at hp
        simp only [Bool.and_eq_true] at hp
        obtain ⟨hdec, hp⟩ := hp
        cases hf : P.contract.init.argFields[j]? with
        | none => simp [hf] at hp
        | some fIdx =>
          rw [hf] at hp
          cases hfe : ex.find? (·.1 == fIdx) with
          | none => simp [hfe] at hp
          | some triple =>
            rcases triple with ⟨fIdx', varId, cls⟩
            simp only [hfe] at hp
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
            obtain ⟨hcls, ho⟩ := hp
            subst ho
            have hfEq : fIdx' = fIdx := by simpa using List.find?_some hfe
            subst fIdx'
            obtain ⟨fv, hv', hfv, henv, hvr⟩ := hex fIdx varId cls hfe
            simp only [evalOp, henv, Option.some.injEq] at hv
            subst hv
            refine ⟨fv, ?_, hcls ▸ hvr⟩
            rw [hargs hdec j fIdx hf, hfv]
      | effect q =>
        rw [hi] at hp
        dsimp only at hp
        cases hfe : P.contract.init.effects.find? (·.provider == q) with
        | none => simp [hfe] at hp
        | some e =>
          rw [hfe] at hp
          cases hfs : effectSlot? P e with
          | none => simp [hfs] at hp
          | some sp_a =>
            rcases sp_a with ⟨sp, a⟩
            simp only [hfs] at hp
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
            obtain ⟨hcls, ho⟩ := hp
            subst ho
            obtain ⟨rf, hrf, hrel⟩ := heff q e hfe
            simp only [evalOp, Option.some.injEq] at hv
            subst hv
            refine ⟨rf, hrf, ?_⟩
            rw [hcls]
            unfold effectSlot? at hfs
            unfold EffectRefRel at hrel
            cases hsrc : e.source with
            | contractField idx =>
              rw [hsrc] at hfs hrel
              rw [hrel.2.1 sp a hfs]
              exact ⟨rfl, rfl, rfl, rfl⟩
            | rootProvider => simp [hsrc] at hfs
            | usesParam _ => simp [hsrc] at hfs

/-- `wordBytes` roundtrips through `uInt256OfByteArray` when `x < 2 ^ 256`. -/
private theorem uInt256OfByteArray_wordBytes_toNat {x : Nat} (hx : x < 2 ^ 256) :
    (uInt256OfByteArray ⟨(wordBytes x).toList.toArray⟩).toNat = x := by
  have hba : (⟨(wordBytes x).toList.toArray⟩ : ByteArray) = wordBytes x := by
    rw [Reasoning.Theory.byteArray_toList_eq, Array.toArray_toList]
  rw [hba, wordBytes, Reasoning.Theory.uInt256OfByteArray_toByteArray, UInt256.toNat_ofNat_of_lt hx]

/-- `fragsOf ((wordBytes x).toList.map MByte.byte) = none`: plain bytes contain no pointer fragment. -/
private theorem fragsOf_plain_bytes (x : Nat) :
    Fe.Sonatina.H.fragsOf ((wordBytes x).toList.map MByte.byte) = none := by
  have hlen : (wordBytes x).toList.length = 32 := by rw [Fe.Sonatina.H.toList_length, Fe.Sonatina.H.wordBytes_size]
  cases hl : (wordBytes x).toList with
  | nil => simp [hl] at hlen
  | cons b bs => rfl

/-- Allocating a 1-field `i256` struct `@layout` and storing `initLen` at field 0 establishes `StRel G₁ s₁ w st₂`
    and `ValRel G₁ s₁ (.obj codeArgsClass) (.ref (.cell 0 [])) (some (.ptr blk 0))`. -/
private theorem alloc_store_codeArgs {structs : List (String × List Fe.Sonatina.Ty)}
    {layout : String} (hlu : structs.lookup layout = some [.int 256])
    {st₀ : Fe.Sonatina.H.State} {w : World} (hrel : StRel ({ structs := structs } : W) {} w st₀)
    {initLen : Nat} (hinit : initLen < 2 ^ 256) {addr : Nat} {fresh : List UInt8} (hfLen : fresh.length = 32)
    (target : TypeId) :
    let blk := st₀.blocks.size
    let st₁ := st₀.allocObj 32 addr fresh
    let st₂ := st₁.write (.at blk 0) (Fe.Sonatina.H.Val.int 256 initLen).cells
    let G₁ : W := { structs := structs, objs := [⟨0, blk, codeArgsClass, .struct layout⟩] }
    let s₁ : InterpState := { cells := #[some (.agg #[.int initLen])], tys := #[target] }
    st₁.range (.ptr blk 0) 32 = some (.at blk 0) ∧
    StRel G₁ s₁ w st₂ ∧
    ValRel G₁ s₁ (.obj codeArgsClass) (.ref (.cell 0 [])) (some (.ptr blk 0)) := by
  intro blk st₁ st₂ G₁ s₁
  have hszL : Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel (.struct layout) = some 32 := by
    simp [Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hlu]
  have hw256 : 256 ∈ Fe.Sonatina.H.widths := by decide
  have hhtL : Fe.Sonatina.H.Ty.hType structs Fe.Sonatina.H.sizeFuel (.struct layout) = true := by
    simp [Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, hlu, hw256]
  have htmL : tyMatchesClass structs Fe.Sonatina.H.sizeFuel (.struct layout) codeArgsClass = true := by
    simp [tyMatchesClass, Fe.Sonatina.H.sizeFuel, hlu, matchFields, hw256]
  have hget1 : st₁.blocks[blk]? = some ⟨32, (fresh.map MByte.unw).toArray, addr, .obj⟩ := by
    have h := Fe.Sonatina.H.allocObj_get? st₀ 32 addr fresh blk
    simpa [st₁, blk] using h
  have hrange1 : st₁.range (.ptr blk 0) 32 = some (.at blk 0) := by
    simp [Fe.Sonatina.H.State.range, hget1]
  have hclen : (Fe.Sonatina.H.Val.int 256 initLen).cells.length = 32 :=
    Fe.Sonatina.H.cells_length _ rfl
  have hget2 : ∃ blk2, st₂.blocks[blk]? = some blk2 ∧ blk2.kind = .obj ∧ blk2.size = 32 ∧ blk2.bytes.size = 32 := by
    have hg := Fe.Sonatina.H.write_blocks_get? st₁ blk 0 (Fe.Sonatina.H.Val.int 256 initLen).cells blk
    rw [hget1] at hg
    simp only [↓reduceIte, Option.map_some] at hg
    refine ⟨_, hg, rfl, rfl, ?_⟩
    have hbs := Fe.Sonatina.H.write_bytes_size st₁ blk 0 (Fe.Sonatina.H.Val.int 256 initLen).cells blk
    simp only [hget1, hg, Option.map_some, Option.some.injEq] at hbs
    rw [hbs]
    simp [hfLen]
  obtain ⟨blk2, hblk2, hkind2, hsz2, hbytes2⟩ := hget2
  have hblk1lt : blk < st₁.blocks.size := by simp [st₁, blk, Fe.Sonatina.H.allocObj_size]
  have hblk1sz : st₁.blocks[blk].bytes.size = 32 := by
    have h1 : st₁.blocks[blk] = ⟨32, (fresh.map MByte.unw).toArray, addr, .obj⟩ :=
      Option.some.inj ((Array.getElem?_eq_getElem hblk1lt).symm.trans hget1)
    rw [h1]
    simp [hfLen]
  have hwbLen : (wordBytes initLen).toList.length = 32 := by
    rw [Fe.Sonatina.H.toList_length, Fe.Sonatina.H.wordBytes_size]
  have hcell2 : ∀ i (hi : i < 32), st₂.cell blk i = MByte.byte ((wordBytes initLen).toList[i]'(by omega)) := by
    intro i hi
    have hc := Fe.Sonatina.H.cell_write st₁ blk 0 (Fe.Sonatina.H.Val.int 256 initLen).cells blk i
      hblk1lt (by rw [hclen, hblk1sz])
    simp only [↓reduceIte, Nat.zero_le, and_self, Nat.sub_zero] at hc
    rw [hc]
    simp only [Fe.Sonatina.H.Val.cells, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : i < (wordBytes initLen).toList.length),
      Option.map_some, Option.getD_some]
  have hcellsAt2 : st₂.cellsAt blk 0 32 = (wordBytes initLen).toList.map MByte.byte := by
    apply List.ext_getElem
    · simp [Fe.Sonatina.H.State.cellsAt, hblk2, hwbLen]
    · intro i h1 h2
      have hi : i < 32 := by simpa [Fe.Sonatina.H.State.cellsAt, hblk2] using h1
      have hc := hcell2 i hi
      simp only [Fe.Sonatina.H.State.cell, hblk2, Option.map_some, Option.getD_some,
        Array.getD, show i < blk2.bytes.size by omega, ↓reduceDIte] at hc
      simp only [Fe.Sonatina.H.State.cellsAt, hblk2, List.getElem_map, List.getElem_range, Nat.zero_add,
        Array.getD, show i < blk2.bytes.size by omega, ↓reduceDIte, hc]
  have hallWr2 : (st₂.cellsAt blk 0 32).all MByte.written = true := by
    rw [hcellsAt2, List.all_map]
    simp [Function.comp_def, MByte.written]
  have hload2 : st₂.load blk 0 (.int 256) = some (.int 256 initLen) := by
    unfold Fe.Sonatina.H.State.load
    dsimp only
    rw [hcellsAt2]
    have hmap : (((wordBytes initLen).toList.map MByte.byte).mapM (fun c : MByte => c.val? st₂.addrOf)) =
        some (wordBytes initLen).toList := by
      have hv := Fe.Sonatina.H.cells_val st₂ (.int 256 initLen) rfl
      simpa [Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
        Nat.mod_eq_of_lt hinit] using hv
    rw [hmap, fragsOf_plain_bytes]
    simp only [uInt256OfByteArray_wordBytes_toNat hinit, hinit, ↓reduceIte]
  have hloadTy2 : st₂.loadTy structs blk Fe.Sonatina.H.sizeFuel 0 (.struct layout) =
      some (.agg [.int 256 initLen], 32) := by
    unfold Fe.Sonatina.H.State.loadTy
    simp only [Fe.Sonatina.H.sizeFuel, Fe.Sonatina.Ty.fieldTys, hlu, Option.pure_def]
    simp [Fe.Sonatina.H.State.loadTy, hload2]
  have hfrags2 : BlockFragsOk st₂ blk := by
    intro b' hb' c hc b0 o0 i0 hceq
    rw [hblk2] at hb'; cases hb'
    obtain ⟨k, hk, hget⟩ := Array.mem_iff_getElem.mp hc
    have hk32 : k < 32 := by omega
    have hc2 := hcell2 k hk32
    simp only [Fe.Sonatina.H.State.cell, hblk2, Option.map_some, Option.getD_some, Array.getD, hk, ↓reduceDIte] at hc2
    have hc3 : blk2.bytes[k] = MByte.byte ((wordBytes initLen).toList[k]'(by omega)) := hc2
    rw [hget, hceq] at hc3
    cases hc3
  have hvrRoot : ValRel G₁ s₁ codeArgsClass (.agg #[.int initLen]) (some (.agg [.int 256 initLen])) := by
    show FieldsRel G₁ s₁ (.cons (.word 256 false) .nil) [.int initLen] [.int 256 initLen]
    refine ⟨?_, trivial⟩
    refine ⟨rfl, ?_, by decide, ?_⟩
    · simp only [Sem.IntTy.pattern]
      have hmod : ((initLen : Int) % ((2 ^ 256 : Nat) : Int)) = (initLen : Int) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg initLen) (Int.ofNat_lt.mpr hinit)
      rw [hmod, Int.toNat_natCast]
    · simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq]
      exact ⟨Int.natCast_nonneg initLen, by
        have hlt : (initLen : Int) < ((2 ^ 256 : Nat) : Int) := Int.ofNat_lt.mpr hinit
        norm_num at hlt ⊢; omega⟩
  have hvrObj : ValRel G₁ s₁ (.obj codeArgsClass) (.ref (.cell 0 [])) (some (.ptr blk 0)) := by
    refine ⟨by simp [G₁], ⟨.agg #[.int initLen], rfl⟩, ⟨0, blk, codeArgsClass, .struct layout⟩,
      List.mem_cons_self, rfl, rfl, ?_⟩
    simp [partAt]
  have hstRel : StRel G₁ s₁ w st₂ :=
    { world := by
        have hw1 : st₁.world = st₀.world := rfl
        have hw2 : st₂.world = st₁.world := by simp [st₂, Fe.Sonatina.H.State.write]
        show WorldEq w st₂.world
        rw [hw2, hw1]
        exact hrel.world
      objs :=
        { inj := .cons (fun _ h => (nomatch h)) .nil
          cellFree := fun e he => by
            rcases List.mem_singleton.mp he with rfl
            rfl
          tyMatch := fun e he => by
            rcases List.mem_singleton.mp he with rfl
            exact htmL
          frags := fun e he => by
            rcases List.mem_singleton.mp he with rfl
            exact hfrags2
          block := fun e he => by
            rcases List.mem_singleton.mp he with rfl
            exact ⟨32, hszL, ⟨blk2, hblk2, hkind2, hsz2, hbytes2, by decide⟩⟩
          cell := fun e he => by
            rcases List.mem_singleton.mp he with rfl
            refine ⟨some (.agg #[.int initLen]), rfl, 32, .agg [.int 256 initLen], hszL, hallWr2, ?_, hvrRoot⟩
            dsimp only [G₁]; simp only [LoadAt, hhtL, ↓reduceIte, hszL]; exact ⟨32, hloadTy2⟩ }
      heap :=
        { block := fun _ h => (nomatch h)
          inj := .nil
          disj := .nil
          inMem := fun _ h => (nomatch h)
          bytes := fun _ h => (nomatch h)
          size := hrel.heap.size
          memGe := hrel.heap.memGe
          memLt := hrel.heap.memLt }
      writtenLt := fun _ _ _ h => nomatch h
      objWritten := fun _ _ _ h => nomatch h
      req := by
        have hr1 : st₁.heapReq = st₀.heapReq := rfl
        have hr2 : st₂.heapReq = st₁.heapReq := by simp [st₂, Fe.Sonatina.H.State.write]
        rw [hr2, hr1]; exact hrel.req
      sum := by
        have hr1 : st₁.heapReq = st₀.heapReq := rfl
        have hr2 : st₂.heapReq = st₁.heapReq := by simp [st₂, Fe.Sonatina.H.State.write]
        rw [hr2, hr1]; exact hrel.sum }
  exact ⟨hrange1, hstRel, hvrObj⟩

private theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (j : Nat) x y, xs[j]? = some x → ys[j]? = some y → R x y
  | [], [], .nil, _, _, _, hx, _ => by simp at hx
  | _ :: _, _ :: _, .cons h _, 0, _, _, hx, hy => by simp at hx hy; subst hx hy; exact h
  | _ :: _, _ :: _, .cons _ hr, j + 1, x, y, hx, hy => forall₂_getElem? hr j x y hx hy

/-- Running an `initTailOk` statement tail (`ExecBody`) + terminator `.base (.ret [])` simulates `entryEffects` +
    `callFunc init`. -/
private theorem initTail_body_sim {P : Program} {fns : List FnRec} {S : HSection} {I : ExecutionEnv}
    {regionLen : Nat} {creations : List (String × ByteArray)} {G : W} {s : InterpState} {w : World}
    {hs : Fe.Sonatina.H.State} {env : HEnv} {ex : List (Nat × Nat × Class)} {fields args : Array Value}
    {stmts : List HStmt} {term : HTerm} {user : Bool} {bo : BOut} {used : Nat}
    (heffOk : P.contract.init.effects.toList.all (armEffectOk P) = true)
    (htail : initTailOk P S.module fns ex stmts term used = some user)
    (hbody : ExecBody S I env stmts hs bo)
    (hrel : StRel G s w hs)
    (hused : G.req0 + G.spent ≤ used)
    (hex : ∀ fIdx v c, ex.find? (·.1 == fIdx) = some (fIdx, v, c) →
      ∃ fv hv, fields[fIdx]? = some fv ∧ env[v]? = some hv ∧ ValRel G s c fv (some hv))
    (hargs : P.contract.init.decode.isSome →
      ∀ (j fIdx : Nat), P.contract.init.argFields[j]? = some fIdx → args[j]? = fields[fIdx]?)
    (hargsLen : args.size = if P.contract.init.decode.isSome then P.contract.init.argFields.size else 0) :
    term = .base (.ret []) ∧
    (∀ env' hs', bo = .cont env' hs' → ∃ s' w',
      (((do let effs ← entryEffects P (specHost regionLen creations) P.contract.init.effects
            let _ ← callFunc P (specHost regionLen creations) P.contract.init.func args effs
            pure () : InterpM Fe.EVM.Env World Unit).run s).run).exec I w = some (.ok (.ok ((), s'), w')) ∧
      WorldRel w' hs') ∧
    (∀ out, bo = .halt out → ∃ e,
      (((do let effs ← entryEffects P (specHost regionLen creations) P.contract.init.effects
            let _ ← callFunc P (specHost regionLen creations) P.contract.init.func args effs
            pure () : InterpM Fe.EVM.Env World Unit).run s).run).exec I w = some (.error e) ∧
      OutMatches out e) := by
  obtain ⟨effs, sE, heffExec, hkE, hEffOk, hEffRel⟩ :=
    initEffects_exec heffOk (regionLen := regionLen) (creations := creations) (I := I) s w
  have hrelE : StRel G sE w hs := hrel.keepCells hkE
  have htailSpec :
      (((do let effs' ← entryEffects P (specHost regionLen creations) P.contract.init.effects
            let _ ← callFunc P (specHost regionLen creations) P.contract.init.func args effs'
            pure () : InterpM Fe.EVM.Env World Unit).run s).run).exec I w =
      (((do let _ ← callFunc P (specHost regionLen creations) P.contract.init.func args effs
            pure () : InterpM Fe.EVM.Env World Unit).run sE).run).exec I w := by
    simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, heffExec]
  unfold initTailOk at htail
  split at htail
  · -- Empty body: `return`
    split at htail
    · next hc =>
      cases htail
      obtain ⟨hemp, h0⟩ := Bool.and_eq_true_iff.mp hc
      have hargs0 : args = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        rw [hargsLen]
        cases hdec : P.contract.init.decode with
        | none => rfl
        | some _ =>
          rw [hdec] at h0
          simp only [Option.isSome_some, Bool.not_true, Bool.false_or, Array.isEmpty_iff_size_eq_zero] at h0
          simpa using h0
      subst hargs0
      cases hbody with
      | nil =>
        refine ⟨rfl, fun _ _ h => ?_, fun _ h => (nomatch h)⟩
        cases h
        refine ⟨sE, w, ?_, hrel.world⟩
        rw [htailSpec]
        have hemb := callFunc_emptyBody (I := I) hemp (specHost regionLen creations) effs sE w
        simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hemb, StateT.run_pure, ExceptT.run_pure,
          Fe.M.exec_pure]
    · cases htail
  · -- Call user init + return
    split at htail
    · next g os hcall =>
      cases htail
      unfold initCallOk at hcall
      cases hr : recOf fns g with
      | none => simp [hr] at hcall
      | some rInit =>
        rw [hr] at hcall
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcall
        obtain ⟨⟨⟨⟨⟨⟨hfunc, harity⟩, hargsOk⟩, hret⟩, hnoEC⟩, hbud⟩, hcf⟩ := hcall
        have hcheck := checkFnB_of_checkFnsB hcf (mem_closureP P S.module fns rInit) (FnRec.isHeap_of_func? hfunc)
        have hbd : budgetOf (computeBudgets P S.module (closureP P S.module fns rInit)) rInit.symbol > 0 →
            G.req0 + G.spent + budgetOf (computeBudgets P S.module (closureP P S.module fns rInit)) rInit.symbol <
              Fe.Sonatina.H.heapBudget := fun _ => by omega
        have hsym := recOf_symbol hr
        rcases body_call hbody with ⟨vs, vals, st', env', hvs, hcallRun, hbv, hr'⟩ | ⟨vs, out', hvs, hcallRun, ho'⟩
        · cases hr'
          have hfrArgs := initArgsOk_rel hargsOk hvs
            (fun fIdx v c hf => by
              obtain ⟨fv, hv, h1, h2, h3⟩ := hex fIdx v c hf
              exact ⟨fv, hv, h1, h2, h3.mono (W.le_refl G) (hkE.weakenG G)⟩)
            hargs hEffRel
          have hargsRel : ArgsRel G sE rInit args effs vs :=
            ⟨hargsLen.trans harity.symm, hfrArgs.length_eq.symm,
              forall₂_getElem? hfrArgs, hEffOk⟩
          rw [← hsym] at hcallRun
          obtain ⟨G', v', s', w', _, _, _, hretTo, _, hrel'⟩ :=
            (funcSimB hcf hcheck hfunc hcallRun hbd hargsRel.toB (fun _ i a hi ha => by
            have hlt : i < (if P.contract.init.decode.isSome then P.contract.init.argFields.size else 0) := by
              have hsz := (Array.getElem?_eq_some_iff.mp ha).1; rw [hargsRel.1, harity] at hsz; exact hsz
            have hm := List.all_eq_true.mp hnoEC i (List.mem_range.mpr hlt)
            simp [hi] at hm) hrelE).1 _ _ rfl
          refine ⟨rfl, fun env'' hs'' h => ?_, fun _ h => (nomatch h)⟩
          cases h
          have hcallExec := callFunc_returnsTo hretTo
          refine ⟨s', w', ?_, hrel'.world⟩
          rw [htailSpec, exec_bind_ok hcallExec]
          rfl
        · cases ho'
          have hfrArgs := initArgsOk_rel hargsOk hvs
            (fun fIdx v c hf => by
              obtain ⟨fv, hv, h1, h2, h3⟩ := hex fIdx v c hf
              exact ⟨fv, hv, h1, h2, h3.mono (W.le_refl G) (hkE.weakenG G)⟩)
            hargs hEffRel
          have hargsRel : ArgsRel G sE rInit args effs vs :=
            ⟨hargsLen.trans harity.symm, hfrArgs.length_eq.symm,
              forall₂_getElem? hfrArgs, hEffOk⟩
          rw [← hsym] at hcallRun
          obtain ⟨e', hexit, hm⟩ := (funcSimB hcf hcheck hfunc hcallRun hbd hargsRel.toB (fun _ i a hi ha => by
            have hlt : i < (if P.contract.init.decode.isSome then P.contract.init.argFields.size else 0) := by
              have hsz := (Array.getElem?_eq_some_iff.mp ha).1; rw [hargsRel.1, harity] at hsz; exact hsz
            have hm := List.all_eq_true.mp hnoEC i (List.mem_range.mpr hlt)
            simp [hi] at hm) hrelE).2 _ rfl quietB_nil
          refine ⟨rfl, fun _ _ h => (nomatch h), fun out'' h => ?_⟩
          cases h
          have hcallExec := callFunc_exitsWith hexit
          refine ⟨e', ?_, hm⟩
          rw [htailSpec]
          exact exec_bind_exit hcallExec
    · cases htail
  · cases htail

/-- Helper: `stepInst` on `symSize "."` when `S.symbols.lookup "." = some (0, initLen)`. -/
private theorem step_symSize_own {S : HSection} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {initLen : Nat} (hown : S.symbols.lookup "." = some (0, initLen)) :
    stepInst S.ctx I env st (.base (.symSize ".")) = .ok [.int 256 initLen] st := by
  simp [stepInst, Fe.Sonatina.H.HSection.ctx, hown]

/-- Helper: `stepInst` on `evm .codeSize []`. -/
private theorem step_codeSize {S : HSection} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    (hlt : I.code.size < 2 ^ 256) :
    stepInst S.ctx I env st (.base (.evm .codeSize [])) = .ok [.int 256 I.code.size] st := by
  simp [stepInst, Fe.Sonatina.H.evmH, Fe.Sonatina.EvmOp.arity, Fe.Sonatina.EvmOp.memFree,
    Fe.Sonatina.H.liftFe, Fe.Sonatina.EvmOp.run, Fe.EVM.codesize, Fe.Sonatina.word,
    Fe.Sonatina.H.ofSonatina, UInt256.toNat_ofNat_of_lt hlt]

/-- Helper: `stepInst` on `cmp .lt (.var v6) (.var v5)`. -/
private theorem step_lt_u256 {S : HSection} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {v6 v5 a b : Nat} (h6 : env[v6]? = some (.int 256 a)) (h5 : env[v5]? = some (.int 256 b))
    (_ha : a < 2 ^ 256) (_hb : b < 2 ^ 256) :
    stepInst S.ctx I env st (.base (.cmp .lt (.var v6) (.var v5))) =
      .ok [.int 1 (if a < b then 1 else 0)] st := by
  by_cases hlt : a < b <;>
    simp [stepInst, evalOp, h6, h5, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, hlt]

/-- Helper: `stepInst` on `ovf .usubo (.var v6) (.var v5)` when `b ≤ a < 2 ^ 256`. -/
private theorem step_usubo_noovf {S : HSection} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {v6 v5 a b : Nat} (h6 : env[v6]? = some (.int 256 a)) (h5 : env[v5]? = some (.int 256 b))
    (ha : a < 2 ^ 256) (hba : b ≤ a) :
    stepInst S.ctx I env st (.base (.ovf .usubo (.var v6) (.var v5))) =
      .ok [.int 256 (a - b), .int 1 0] st := by
  have hnotlt : ¬ a < b := by omega
  have hwrap : Fe.Sonatina.wrap 256 ((a : Int) - (b : Int)) = a - b := by
    unfold Fe.Sonatina.wrap
    have hdiff : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
    have hmod : (((a - b : Nat) : Int) % (2 ^ 256 : Int)) = ((a - b : Nat) : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hdiff, hmod, Int.toNat_natCast]
  simp [stepInst, evalOp, h6, h5, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
    Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.OvfOp.eval, Fe.Sonatina.H.binVal,
    Fe.Sonatina.BinOp.eval, Fe.Sonatina.BinOp.generic, hnotlt, hwrap]

private theorem prologueAlloc?_some {f : HFunc} {v0 : Nat} {layout : String} {b1 : Nat}
    (h : prologueAlloc? f = some (v0, layout, b1)) :
    ∃ id0 t0, f.blocks.head? = some ⟨id0, [], [⟨[(v0, t0)], .objAlloc (.struct layout)⟩], .base (.jump b1)⟩ := by
  unfold prologueAlloc? at h
  split at h
  · rename_i id0 v0' t0' layout' b1' hb
    cases h
    exact ⟨id0, t0', hb⟩
  · cases h

private theorem guardNotClobber?_some {f : HFunc} {b v0 bC : Nat}
    (hg : guardNotClobber? f b v0 = some bC) :
    ∃ id x y z tx ty tz bR,
      f.block? b = some ⟨id, [],
        [⟨[(x, tx)], .base (.evm .callValue [])⟩,
         ⟨[(y, ty)], .base (.cmp .eq (.var x) (.imm 256 0))⟩,
         ⟨[(z, tz)], .base (.isZero (.var y))⟩],
        .base (.br (.var z) bR bC)⟩ ∧
      x ≠ v0 ∧ y ≠ v0 ∧ z ≠ v0 ∧ revertEmpty f bR = true := by
  unfold guardNotClobber? at hg
  split at hg
  · rename_i id x tx y ty x' z tz y' z' bR bC' hb
    split at hg
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, hxv, hyv, hzv, hrev⟩ := hc
      cases hg
      exact ⟨_, _, _, _, _, _, _, _, hb, hxv, hyv, hzv, hrev⟩
    · cases hg
  · cases hg

/-- Running `guardNotClobber?` preserves `env[v0]?`. -/
private theorem guardNotClobber_run {S : HSection} {I : ExecutionEnv} {f : HFunc} {b v0 bC : Nat}
    (hg : guardNotClobber? f b v0 = some bC) {env : HEnv} {prev : Option Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    (h : ExecBlocks S I f env prev b st o) :
    (I.weiValue.toNat = 0 ∧ ∃ env', ExecBlocks S I f env' (some b) bC st o ∧ env'[v0]? = env[v0]?) ∨
    (I.weiValue.toNat ≠ 0 ∧ o = .halt (.ends (.error (.revert ByteArray.empty)))) := by
  obtain ⟨id, x, y, z, tx, ty, tz, bR, hb, hxv, hyv, hzv, hrev⟩ := guardNotClobber?_some hg
  have hcv : ∀ body term, Fe.Sonatina.H.enter S.module.structs env prev ⟨id, [], body, term⟩ = some env :=
    fun _ _ => rfl
  have h3 : ∀ bo, ExecBody S I env
      [⟨[(x, tx)], .base (.evm .callValue [])⟩,
       ⟨[(y, ty)], .base (.cmp .eq (.var x) (.imm 256 0))⟩,
       ⟨[(z, tz)], .base (.isZero (.var y))⟩] st bo →
      ∃ env₁, bo = .cont env₁ st ∧ env₁[v0]? = env[v0]? ∧
        env₁[z]? = some (.int 1 (if I.weiValue.toNat = 0 then 0 else 1)) := by
    intro bo hbody
    rcases body_cons rfl hbody with ⟨vals, st', env', hi1, hb1, hr1⟩ | ⟨e, hi1, -⟩ | ⟨hi1, -⟩ <;>
      rw [step_callValue] at hi1 <;> cases hi1
    obtain rfl := bindVals_one hb1
    rcases body_cons rfl hr1 with ⟨vals, st', env', hi2, hb2, hr2⟩ | ⟨e, hi2, -⟩ | ⟨hi2, -⟩ <;>
      rw [step_eq0 (h := Std.TreeMap.getElem?_insert_self)] at hi2 <;> cases hi2
    obtain rfl := bindVals_one hb2
    rcases body_cons rfl hr2 with ⟨vals, st', env', hi3, hb3, hr3⟩ | ⟨e, hi3, -⟩ | ⟨hi3, -⟩ <;>
      rw [step_isZero (h := Std.TreeMap.getElem?_insert_self)] at hi3 <;> cases hi3
    obtain rfl := bindVals_one hb3
    cases hr3
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [insert_ne hzv, insert_ne hyv, insert_ne hxv]
    · rw [Std.TreeMap.getElem?_insert_self]
      by_cases h0 : I.weiValue.toNat = 0 <;> simp [h0]
  cases h with
  | goto hb' he hbody ht hr =>
    rw [hb] at hb'; cases hb'; rw [hcv _ _] at he; cases he
    obtain ⟨env₁, hbo, hv0, hz⟩ := h3 _ hbody
    cases hbo
    by_cases h0 : I.weiValue.toNat = 0
    · left
      simp only [h0, ↓reduceIte] at hz
      simp only [stepTerm, evalOp, hz, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
        Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, bne_self_eq_false,
        Fe.Sonatina.H.TRes.goto.injEq] at ht
      subst ht
      exact ⟨h0, _, hr, hv0⟩
    · right
      simp only [h0, ↓reduceIte] at hz
      simp only [stepTerm, evalOp, hz, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
        Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.TRes.goto.injEq] at ht
      subst ht
      exact ⟨h0, revertEmpty_run hrev hr⟩
  | ret hb' he hbody ht =>
    rw [hb] at hb'; cases hb'; rw [hcv _ _] at he; cases he
    obtain ⟨env₁, hbo, _, hz⟩ := h3 _ hbody; cases hbo
    simp [stepTerm, evalOp, hz, Fe.Sonatina.H.Val.isScalar] at ht
  | halt hb' he hbody ht =>
    rw [hb] at hb'; cases hb'; rw [hcv _ _] at he; cases he
    obtain ⟨env₁, hbo, _, hz⟩ := h3 _ hbody; cases hbo
    simp [stepTerm, evalOp, hz, Fe.Sonatina.H.Val.isScalar] at ht
  | bodyHalt hb' he hbody =>
    rw [hb] at hb'; cases hb'; rw [hcv _ _] at he; cases he
    obtain ⟨_, hbo, _, _⟩ := h3 _ hbody; cases hbo

private theorem fields_get?_lt_of_rel {W : W} {s : InterpState} :
    ∀ {cs : Fields} {vs : List Value} {hvs : List Fe.Sonatina.H.Val},
      FieldsRel W s cs vs hvs → ∀ {i c}, cs.get? i = some c → i < vs.length
  | .nil, _, _, _, _, _, h => by simp [Fields.get?] at h
  | .cons _ cs', v :: vs', hv :: hvs', ⟨_, hrest⟩, 0, _, _ => Nat.zero_lt_succ _
  | .cons _ cs', v :: vs', hv :: hvs', ⟨_, hrest⟩, i + 1, c, h =>
    Nat.succ_lt_succ (fields_get?_lt_of_rel hrest h)
  | .cons _ _, [], _, h, _, _, _ => False.elim h
  | .cons _ _, _ :: _, [], h, _, _, _ => False.elim h

/-- Mapping `argFields` over `fields` succeeds when every `field ∈ argFields` is in bounds of `fields`. -/
private theorem argFields_mapM_exec {P : Program} {fields : Array Value} {cs : Fields}
    {W : W} {s : InterpState} {hvs : List Fe.Sonatina.H.Val}
    (hfr : FieldsRel W s cs fields.toList hvs)
    (hall : P.contract.init.argFields.toList.all (fun field => (cs.get? field).isSome) = true) :
    ∃ args : Array Value,
      (P.contract.init.argFields.mapM (fun field =>
        expectSome s!"init: no field {field} of the decoded arguments" fields[field]?) : InterpM ρ σ (Array Value)) =
        pure args ∧
      args.size = P.contract.init.argFields.size ∧
      ∀ (j fIdx : Nat), P.contract.init.argFields[j]? = some fIdx → args[j]? = fields[fIdx]? := by
  have hbound : ∀ f ∈ P.contract.init.argFields, f < fields.size := by
    intro f hf
    have hsome := List.all_eq_true.mp hall f (Array.mem_toList_iff.mpr hf)
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    simpa using fields_get?_lt_of_rel hfr hc
  refine ⟨P.contract.init.argFields.map (fun f => fields[f]?.getD default), ?_, by simp, ?_⟩
  · apply array_mapM_of
    intro f hf
    have hlt := hbound f hf
    simp [Array.getElem?_eq_getElem hlt, expectSome_some]
  · intro j fIdx hj
    have hlt := hbound fIdx (Array.mem_of_getElem? hj)
    have hjlt : j < P.contract.init.argFields.size := (Array.getElem?_eq_some_iff.mp hj).1
    simp [Array.getElem?_map, hj, Array.getElem?_eq_getElem hlt]

private inductive InitAbiArgsData {α : Type} (P : Program) (M : HModule) (fns : List FnRec) (abi : String)
    (dec : InitDecode) (tail : HFunc → List (Nat × Nat × Class) → List HStmt → HTerm → Nat → Option α) (user : α) :
    Prop where
  | mk
    (f : HFunc)
    (hf : M.func? abi = some f)
    (v0 : Nat)
    (layout : String)
    (b1 : Nat)
    (id0 : Nat)
    (t0 : Fe.Sonatina.Ty)
    (hhead0 : f.blocks.head? = some ⟨id0, [], [⟨[(v0, t0)], .objAlloc (.struct layout)⟩], .base (.jump b1)⟩)
    (hlu : M.structs.lookup layout = some [.int 256])
    (bLen : Nat)
    (hbLen : (if P.contract.init.payable then some b1 else guardNotClobber? f b1 v0) = some bLen)
    (idLen : Nat)
    (v5 v6 v7 : Nat)
    (t5 t6 t7 : Fe.Sonatina.Ty)
    (bRev bSub : Nat)
    (hfbLen : f.block? bLen = some ⟨idLen, [],
      [⟨[(v5, t5)], .base (.symSize ".")⟩,
       ⟨[(v6, t6)], .base (.evm .codeSize [])⟩,
       ⟨[(v7, t7)], .base (.cmp .lt (.var v6) (.var v5))⟩],
      .base (.br (.var v7) bRev bSub)⟩)
    (h50 : v5 ≠ v0)
    (h60 : v6 ≠ v0)
    (h70 : v7 ≠ v0)
    (h65 : v6 ≠ v5)
    (h75 : v7 ≠ v5)
    (h76 : v7 ≠ v6)
    (hrevLen : revertEmpty f bRev = true)
    (idSub : Nat)
    (v10 v11 : Nat)
    (t10 t11 : Fe.Sonatina.Ty)
    (bPan bDec : Nat)
    (hfbSub : f.block? bSub = some ⟨idSub, [],
      [⟨[(v10, t10), (v11, t11)], .base (.ovf .usubo (.var v6) (.var v5))⟩],
      .base (.br (.var v11) bPan bDec)⟩)
    (h10_0 : v10 ≠ v0)
    (h10_5 : v10 ≠ v5)
    (h11_0 : v11 ≠ v0)
    (h11_5 : v11 ≠ v5)
    (h11_10 : v11 ≠ v10)
    (idDec : Nat)
    (v15 vMsg : Nat)
    (t15 tMsg : Fe.Sonatina.Ty)
    (gDec : String)
    (rest : List HStmt)
    (termDec : HTerm)
    (hfbDec : f.block? bDec = some ⟨idDec, [],
      ⟨[(v15, t15)], .objProj (.struct layout) (.var v0) [.imm 256 0]⟩ ::
      ⟨[], .objStore (.int 256) (.var v15) (.var v5)⟩ ::
      ⟨[(vMsg, tMsg)], .base (.call gDec [.var v0, .imm 256 0, .var v10])⟩ :: rest, termDec⟩)
    (h15_0 : v15 ≠ v0)
    (h15_5 : v15 ≠ v5)
    (h15_10 : v15 ≠ v10)
    (rDec : FnRec)
    (hrDec : recOf fns gDec = some rDec)
    (cs : Fields)
    (hretDec : rDec.ret = .agg cs)
    (hDecFunc : rDec.func? = some dec.decode)
    (hDecArity : rDec.arity = 3)
    (hDecParams : rDec.params = [⟨.param 0, .obj codeArgsClass⟩, ⟨.param 1, .word 256 false⟩, ⟨.param 2, .word 256 false⟩])
    (target : TypeId)
    (hMat : decMatOk P dec.decode = some target)
    (hDecBud : budgetOf (computeBudgets P M (closureP P M fns rDec)) rDec.symbol < Fe.Sonatina.H.heapBudget)
    (hDecCf : checkFnsB (computeBudgets P M (closureP P M fns rDec)) P M (closureP P M fns rDec) = true)
    (hArgFieldsOk : P.contract.init.argFields.toList.all (fun field => (cs.get? field).isSome) = true)
    (ex : List (Nat × Nat × Class))
    (rest' : List HStmt)
    (hEx : takeExtracts none vMsg cs [] rest = some (ex, rest'))
    (hTail : tail f ex rest' termDec (budgetOf (computeBudgets P M (closureP P M fns rDec)) rDec.symbol) = some user)

private theorem initAbiArgsWith?_some {α : Type} {P : Program} {M : HModule} {fns : List FnRec} {abi : String}
    {dec : InitDecode} {tail : HFunc → List (Nat × Nat × Class) → List HStmt → HTerm → Nat → Option α} {user : α}
    (h : initAbiArgsWith? P M fns abi dec tail = some user) :
    InitAbiArgsData P M fns abi dec tail user := by
  unfold initAbiArgsWith? at h
  obtain ⟨f, hf, h1⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨v0, layout, b1⟩, hpro, h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨id0, t0, hhead0⟩ := prologueAlloc?_some hpro
  dsimp only at h2
  cases hlu_b : (M.structs.lookup layout == some [.int 256]) with
  | false => rw [hlu_b] at h2; cases h2
  | true =>
    simp only [hlu_b, ↓reduceIte] at h2
    have hlu : M.structs.lookup layout = some [.int 256] := beq_iff_eq.mp hlu_b
    obtain ⟨bLen, hbLen, h3⟩ := Option.bind_eq_some_iff.mp h2
    split at h3
    · rename_i idLen v5 t5 v6 t6 v7 t7 v6' v5' v7' bRev bSub hfbLen
      split at h3
      · rename_i hcLen
        obtain ⟨rfl, rfl, rfl, h50, h60, h70, h65, h75, h76, hrevLen⟩ := hcLen
        split at h3
        · rename_i idSub v10 t10 v11 t11 v6_2 v5_2 v11' bPan bDec hfbSub
          split at h3
          · rename_i hcSub
            obtain ⟨rfl, rfl, rfl, h10_0, h10_5, h11_0, h11_5, h11_10⟩ := hcSub
            split at h3
            · rename_i idDec v15 t15 layout' v0' v15' v5_3 vMsg tMsg gDec v0_2 v10' rest termDec hfbDec
              split at h3
              · rename_i hcDec
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, h15_0, h15_5, h15_10⟩ := hcDec
                cases hrDec : recOf fns gDec with
                | none => rw [hrDec] at h3; cases h3
                | some rDec =>
                  rw [hrDec] at h3; dsimp only at h3
                  cases hretDec : rDec.ret with
                  | agg cs =>
                    rw [hretDec] at h3; dsimp only at h3
                    split at h3
                    · rename_i hcR
                      obtain ⟨hDecFunc, hDecArity, hDecParams, hMatSome, hDecBud, hDecCf, hArgFieldsOk⟩ := hcR
                      obtain ⟨target, hMat⟩ := Option.isSome_iff_exists.mp hMatSome
                      obtain ⟨⟨ex, rest'⟩, hEx, hTail⟩ := Option.bind_eq_some_iff.mp h3
                      exact .mk
                        f hf _ _ b1 id0 t0 hhead0 hlu bLen hbLen
                        idLen _ _ _ t5 t6 t7 bRev bSub hfbLen
                        h50 h60 h70 h65 h75 h76 hrevLen
                        idSub _ _ t10 t11 bPan bDec hfbSub
                        h10_0 h10_5 h11_0 h11_5 h11_10
                        idDec _ vMsg t15 tMsg gDec rest termDec hfbDec
                        h15_0 h15_5 h15_10
                        rDec hrDec cs hretDec hDecFunc hDecArity hDecParams
                        target hMat hDecBud hDecCf hArgFieldsOk ex rest' hEx hTail
                    · cases h3
                  | _ => rw [hretDec] at h3; cases h3
              · cases h3
            · cases h3
          · cases h3
        · cases h3
      · cases h3
    · cases h3

/-- How the run of a block with no phi ends its function, from how its body ends (`blocks_noPhis`). -/
def BlockTail (S : HSection) (I : ExecutionEnv) (f : HFunc) (id : Nat) (term : HTerm) (bo : BOut) (o : FOut) : Prop :=
  (∃ env st d, bo = .cont env st ∧ stepTerm I env st term = .goto d ∧ ExecBlocks S I f env (some id) d st o) ∨
    (∃ env st vals, bo = .cont env st ∧ stepTerm I env st term = .ret vals ∧ o = .ret vals st) ∨
    (∃ env st out, bo = .cont env st ∧ stepTerm I env st term = .halt out ∧ o = .halt out) ∨
    ∃ out, bo = .halt out ∧ o = .halt out

theorem BlockTail.of_halt {S : HSection} {I : ExecutionEnv} {f : HFunc} {id : Nat} {term : HTerm} {out : Fe.Sonatina.H.Outcome}
    {o : FOut} (h : BlockTail S I f id term (.halt out) o) : o = .halt out := by
  rcases h with ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, h, rfl⟩ <;> cases h
  rfl

theorem blockTail_of_blocks {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {prev : Option Nat} {b id : Nat}
    {body : List HStmt} {term : HTerm} {st : Fe.Sonatina.H.State} {o : FOut}
    (hb : f.block? b = some ⟨id, [], body, term⟩) (h : ExecBlocks S I f env prev b st o) :
    ∃ bo, ExecBody S I env body st bo ∧ BlockTail S I f b term bo o := by
  rcases blocks_noPhis hb rfl h with ⟨e, s, d, h1, h2, h3⟩ | ⟨e, s, d, h1, h2, h3⟩ | ⟨e, s, d, h1, h2, h3⟩ | ⟨d, h1, h2⟩
  · exact ⟨_, h1, .inl ⟨e, s, d, rfl, h2, h3⟩⟩
  · exact ⟨_, h1, .inr (.inl ⟨e, s, d, rfl, h2, h3⟩)⟩
  · exact ⟨_, h1, .inr (.inr (.inl ⟨e, s, d, rfl, h2, h3⟩))⟩
  · exact ⟨_, h1, .inr (.inr (.inr ⟨d, rfl, h2⟩))⟩

/-- `initEntry` with constructor arguments, up to them: the non-payable check, the length check, the decoder's call, and
    `k` on the arguments. -/
def initArgsSpec {β : Type} (P : Program) (host : Fe.Host.Host Fe.EVM.Env World) (dec : InitDecode)
    (k : Array Value → InterpM Fe.EVM.Env World β) : InterpM Fe.EVM.Env World β := do
  payGuard P.contract.init.payable host
  let own ← liftHost (host.ctx .currentCodeRegionLen)
  let size ← liftHost (host.ctx .codeSize)
  if size < own then liftHost (Fe.M.revert ByteArray.empty)
  let input ← codeArgsValue P dec.inputTy own
  let v ← callFunc P host dec.decode #[input, .int 0, .int (size - own)] #[]
  match v with
  | .agg fields => do
    let args ← P.contract.init.argFields.mapM fun field =>
      expectSome s!"init: no field {field} of the decoded arguments" fields[field]?
    k args
  | _ => malformed "decoded constructor arguments are no tuple"

/-- Simulation of Template B3 up to the decoded fields: what `htail` shows of the rest of the decoding block and of `k`,
    from related states with the arguments related to the variables that hold them, holds of the whole function and of
    `initArgsSpec`. -/
theorem initArgs_sim {α β : Type} {P : Program} {fns : List FnRec} {abi : String}
    {S : HSection} {I : ExecutionEnv} {w : World} {st : Fe.Sonatina.H.State} {o : FOut} {dec : InitDecode}
    {tail : HFunc → List (Nat × Nat × Class) → List HStmt → HTerm → Nat → Option α} {user : α}
    (hcaTy : codeArgsTyOk P dec.inputTy = true)
    (h : initAbiArgsWith? P S.module fns abi dec tail = some user)
    (he : ExecFunc S I abi [] st o)
    (hrel : StRel ({ structs := S.module.structs } : W) {} w st)
    (initLen : Nat) (hown' : S.symbols.lookup "." = some (0, initLen))
    (hinit : initLen < 2 ^ 256) (hcode : I.code.size < 2 ^ 256)
    (creations : List (String × ByteArray)) (k : Array Value → InterpM Fe.EVM.Env World β)
    {Post : FOut → Option (Except (Exit World) (Except SpecError (β × InterpState) × World)) → Prop}
    (hexit : ∀ out e, OutMatches out e → Post (.halt out) (some (.error e)))
    (htail : ∀ {f : HFunc} {ex : List (Nat × Nat × Class)} {stmts : List HStmt} {term : HTerm} {used id : Nat}
      {env : HEnv} {bo : BOut} {G : W} {s' : InterpState} {w' : World} {st' : Fe.Sonatina.H.State}
      {fields args : Array Value}, tail f ex stmts term used = some user → ExecBody S I env stmts st' bo →
      BlockTail S I f id term bo o → StRel G s' w' st' → G.req0 + G.spent ≤ used →
      (∀ fIdx v c, ex.find? (·.1 == fIdx) = some (fIdx, v, c) →
        ∃ fv hv, fields[fIdx]? = some fv ∧ env[v]? = some hv ∧ ValRel G s' c fv (some hv)) →
      (∀ (j fIdx : Nat), P.contract.init.argFields[j]? = some fIdx → args[j]? = fields[fIdx]?) →
      args.size = P.contract.init.argFields.size →
      Post o ((((k args).run s').run).exec I w')) :
    Post o ((((initArgsSpec P (specHost initLen creations) dec k).run {}).run).exec I w) := by
    obtain ⟨f, hf, v0, layout, b1, id0, t0_, hhead0, hlu, bLen, hbLen,
      idLen, v5, v6, v7, t5, t6, t7, bRev, bSub, hfbLen, h50, h60, h70, h65, h75, h76, hrevLen,
      idSub, v10, v11, t10, t11, bPan, bDec, hfbSub, h10_0, h10_5, h11_0, h11_5, h11_10,
      idDec, v15, vMsg, t15, tMsg, gDec, rest, termDec, hfbDec, h15_0, h15_5, h15_10,
      rDec, hrDec, cs, hretDec, hDecFunc, hDecArity, hDecParams, target, hMat, hDecBud, hDecCf, hArgFieldsOk,
      ex, rest', hEx, hTail⟩ := initAbiArgsWith?_some h
    have hDecCheck := checkFnB_of_checkFnsB hDecCf (mem_closureP P S.module fns rDec) (FnRec.isHeap_of_func? hDecFunc)
    have hszL : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel (.struct layout) = some 32 := by
      simp [Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hlu]
    have hfb0 : f.block? id0 = some ⟨id0, [], [⟨[(v0, t0_)], .objAlloc (.struct layout)⟩], .base (.jump b1)⟩ := by
      cases hbl : f.blocks with
      | nil => simp [hbl] at hhead0
      | cons b0 bs =>
        simp only [hbl, List.head?_cons, Option.some.injEq] at hhead0
        subst hhead0
        simp [Fe.Sonatina.H.HFunc.block?, hbl]
    obtain ⟨e0, env0, he0, hblks⟩ := func_mk hf he
    rw [hhead0] at he0; cases he0
    have hproStep : ∀ (env0 : HEnv) (bo0 : BOut),
        ExecBody S I env0 [⟨[(v0, t0_)], .objAlloc (.struct layout)⟩] st bo0 →
        ∃ addr fresh, fresh.length = 32 ∧ bo0 = .cont (env0.insert v0 (.ptr st.blocks.size 0)) (st.allocObj 32 addr fresh) := by
      intro env0 bo0 hbd0
      cases hbd0 with
      | step hi _ _ => simp [stepInst] at hi
      | exit hi => simp [stepInst] at hi
      | ub hi => simp [stepInst] at hi
      | alloca hsi => cases hsi
      | objAlloc hsi hn ha hf' hbv hr0 =>
        cases hsi
        rw [hszL] at hn; cases hn
        have he1 := bindVals_one hbv; subst he1
        cases hr0
        exact ⟨_, _, hf', rfl⟩
      | malloc hsi => cases hsi
      | exhausted hsi => cases hsi
      | call hsi => cases hsi
      | callHalt hsi => cases hsi
    -- Step block0
    have hAfterPro : ∃ addr fresh env1,
        fresh.length = 32 ∧
        env1[v0]? = some (.ptr st.blocks.size 0) ∧
        ExecBlocks S I f env1 (some id0) b1 (st.allocObj 32 addr fresh) o := by
      have hen0 : ∀ body term, Fe.Sonatina.H.enter S.module.structs env0 none ⟨id0, [], body, term⟩ = some env0 :=
        fun _ _ => rfl
      cases hblks with
      | goto hb' he' hbd0 ht0 hr1 =>
        rw [hfb0] at hb'; cases hb'
        rw [hen0 _ _] at he'; cases he'
        obtain ⟨addr, fresh, hflen, hbo0⟩ := hproStep _ _ hbd0
        cases hbo0
        simp only [stepTerm, Fe.Sonatina.H.TRes.goto.injEq] at ht0; subst ht0
        exact ⟨addr, fresh, _, hflen, Std.TreeMap.getElem?_insert_self, hr1⟩
      | ret hb' he' hbd0 ht0 =>
        rw [hfb0] at hb'; cases hb'
        rw [hen0 _ _] at he'; cases he'
        obtain ⟨_, _, _, hbo0⟩ := hproStep _ _ hbd0; cases hbo0
        simp [stepTerm] at ht0
      | halt hb' he' hbd0 ht0 =>
        rw [hfb0] at hb'; cases hb'
        rw [hen0 _ _] at he'; cases he'
        obtain ⟨_, _, _, hbo0⟩ := hproStep _ _ hbd0; cases hbo0
        simp [stepTerm] at ht0
      | bodyHalt hb' he' hbd0 =>
        rw [hfb0] at hb'; cases hb'
        rw [hen0 _ _] at he'; cases he'
        obtain ⟨_, _, _, hbo0⟩ := hproStep _ _ hbd0; cases hbo0
    obtain ⟨addr, fresh, env1, hflen, hv0_1, hblks1⟩ := hAfterPro
    set st1 := st.allocObj 32 addr fresh
    -- Step optional non-payable guard
    have hAfterPay :
        (∃ env2 prev2, env2[v0]? = some (.ptr st.blocks.size 0) ∧
          (((payGuard P.contract.init.payable (specHost initLen creations)).run {}).run).exec I w =
            some (.ok (.ok ((), {}), w)) ∧
          ExecBlocks S I f env2 prev2 bLen st1 o) ∨
        ((((payGuard P.contract.init.payable (specHost initLen creations)).run {}).run).exec I w =
            some (.error (.revert ByteArray.empty)) ∧
          o = .halt (.ends (.error (.revert ByteArray.empty)))) := by
      have hpayEq := exec_payGuard (I := I) P.contract.init.payable initLen creations {} w
      cases hpay : P.contract.init.payable with
      | true =>
        rw [hpay] at hbLen hpayEq
        simp only [↓reduceIte, Option.some.injEq] at hbLen
        subst hbLen
        exact .inl ⟨env1, some id0, hv0_1, by simpa using hpayEq, hblks1⟩
      | false =>
        rw [hpay] at hbLen hpayEq
        simp only [Bool.false_eq_true, ↓reduceIte] at hbLen
        rcases guardNotClobber_run hbLen hblks1 with ⟨hcv0, env2, hr2, hv0_2⟩ | ⟨hcvNe, hoRev⟩
        · exact .inl ⟨env2, some b1, hv0_2.trans hv0_1, by simpa [hcv0] using hpayEq, hr2⟩
        · exact .inr ⟨by simpa [hcvNe] using hpayEq, hoRev⟩
    rcases hAfterPay with ⟨env2, prev2, hv0_2, hpayOk, hblksLen⟩ | ⟨hpayRev, rfl⟩
    · -- Step `bLen`: sym_size ., evm_code_size, lt, br
      have hLenBody : ∀ bo, ExecBody S I env2
          [⟨[(v5, t5)], .base (.symSize ".")⟩,
           ⟨[(v6, t6)], .base (.evm .codeSize [])⟩,
           ⟨[(v7, t7)], .base (.cmp .lt (.var v6) (.var v5))⟩] st1 bo →
          ∃ env3, bo = .cont env3 st1 ∧
            env3[v0]? = some (.ptr st.blocks.size 0) ∧
            env3[v5]? = some (.int 256 initLen) ∧
            env3[v6]? = some (.int 256 I.code.size) ∧
            env3[v7]? = some (.int 1 (if I.code.size < initLen then 1 else 0)) := by
        intro bo hbd
        cases hbd with
        | step hi5 hbv5 hr5 =>
          rw [step_symSize_own hown'] at hi5; cases hi5
          have he5 := bindVals_one hbv5; subst he5
          cases hr5 with
          | step hi6 hbv6 hr6 =>
            rw [step_codeSize hcode] at hi6; cases hi6
            have he6 := bindVals_one hbv6; subst he6
            have h5_at6 : ((env2.insert v5 (.int 256 initLen)).insert v6 (.int 256 I.code.size))[v5]? =
                some (.int 256 initLen) := by
              rw [insert_ne h65, Std.TreeMap.getElem?_insert_self]
            cases hr6 with
            | step hi7 hbv7 hr7 =>
              rw [step_lt_u256 Std.TreeMap.getElem?_insert_self h5_at6 hcode hinit] at hi7
              cases hi7
              have he7 := bindVals_one hbv7; subst he7
              cases hr7
              refine ⟨_, rfl, ?_, ?_, ?_, Std.TreeMap.getElem?_insert_self⟩
              · rw [insert_ne h70, insert_ne h60, insert_ne h50, hv0_2]
              · rw [insert_ne h75, h5_at6]
              · rw [insert_ne h76, Std.TreeMap.getElem?_insert_self]
            | exit hi7 => rw [step_lt_u256 Std.TreeMap.getElem?_insert_self h5_at6 hcode hinit] at hi7; cases hi7
            | ub hi7 => rw [step_lt_u256 Std.TreeMap.getElem?_insert_self h5_at6 hcode hinit] at hi7; cases hi7
            | alloca hi7 => cases hi7
            | objAlloc hi7 => cases hi7
            | malloc hi7 => cases hi7
            | exhausted hi7 => cases hi7
            | call hi7 => cases hi7
            | callHalt hi7 => cases hi7
          | exit hi6 => rw [step_codeSize hcode] at hi6; cases hi6
          | ub hi6 => rw [step_codeSize hcode] at hi6; cases hi6
          | alloca hi6 => cases hi6
          | objAlloc hi6 => cases hi6
          | malloc hi6 => cases hi6
          | exhausted hi6 => cases hi6
          | call hi6 => cases hi6
          | callHalt hi6 => cases hi6
        | exit hi5 => rw [step_symSize_own hown'] at hi5; cases hi5
        | ub hi5 => rw [step_symSize_own hown'] at hi5; cases hi5
        | alloca hi5 => cases hi5
        | objAlloc hi5 => cases hi5
        | malloc hi5 => cases hi5
        | exhausted hi5 => cases hi5
        | call hi5 => cases hi5
        | callHalt hi5 => cases hi5
      have hAfterLen :
          (I.code.size < initLen ∧ o = .halt (.ends (.error (.revert ByteArray.empty)))) ∨
          (initLen ≤ I.code.size ∧ ∃ env3,
            env3[v0]? = some (.ptr st.blocks.size 0) ∧
            env3[v5]? = some (.int 256 initLen) ∧
            env3[v6]? = some (.int 256 I.code.size) ∧
            ExecBlocks S I f env3 (some bLen) bSub st1 o) := by
        have henL : ∀ body term, Fe.Sonatina.H.enter S.module.structs env2 prev2 ⟨idLen, [], body, term⟩ = some env2 :=
        fun _ _ => rfl
        cases hblksLen with
        | goto hb' he' hbd ht hr =>
          rw [hfbLen] at hb'; cases hb'; rw [henL _ _] at he'; cases he'
          obtain ⟨env3, hbo, hv0_3, hv5_3, hv6_3, hv7_3⟩ := hLenBody _ hbd
          cases hbo
          by_cases hlt : I.code.size < initLen
          · left
            simp only [hlt, ↓reduceIte] at hv7_3
            simp only [stepTerm, evalOp, hv7_3, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
              Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.TRes.goto.injEq] at ht
            subst ht
            exact ⟨hlt, revertEmpty_run hrevLen hr⟩
          · right
            have hge : initLen ≤ I.code.size := by omega
            simp only [hlt, ↓reduceIte] at hv7_3
            simp only [stepTerm, evalOp, hv7_3, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
              Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, bne_self_eq_false,
              Fe.Sonatina.H.TRes.goto.injEq] at ht
            subst ht
            exact ⟨hge, _, hv0_3, hv5_3, hv6_3, hr⟩
        | ret hb' he' hbd ht =>
          rw [hfbLen] at hb'; cases hb'; rw [henL _ _] at he'; cases he'
          obtain ⟨env3, hbo, _, _, _, hv7_3⟩ := hLenBody _ hbd; cases hbo
          simp [stepTerm, evalOp, hv7_3, Fe.Sonatina.H.Val.isScalar] at ht
        | halt hb' he' hbd ht =>
          rw [hfbLen] at hb'; cases hb'; rw [henL _ _] at he'; cases he'
          obtain ⟨env3, hbo, _, _, _, hv7_3⟩ := hLenBody _ hbd; cases hbo
          simp [stepTerm, evalOp, hv7_3, Fe.Sonatina.H.Val.isScalar] at ht
        | bodyHalt hb' he' hbd =>
          rw [hfbLen] at hb'; cases hb'; rw [henL _ _] at he'; cases he'
          obtain ⟨_, hbo, _, _, _, _⟩ := hLenBody _ hbd; cases hbo
      have hctxOwn : (((liftHost ((specHost initLen creations).ctx .currentCodeRegionLen) : InterpM Fe.EVM.Env World Nat).run {}).run).exec I w =
          some (.ok (.ok (initLen, {}), w)) := by
        simp [go_liftHost, specHost_regionLen, Fe.M.exec_pure]
      have hctxSz : (((liftHost ((specHost initLen creations).ctx .codeSize) : InterpM Fe.EVM.Env World Nat).run {}).run).exec I w =
          some (.ok (.ok (I.code.size, {}), w)) := by
        simp [go_liftHost, specHost_codeSize, Fe.EVM.codesize, Fe.M.exec_read,
          Fe.M.exec_map, UInt256.toNat_ofNat_of_lt hcode]
      rcases hAfterLen with ⟨hlt, rfl⟩ | ⟨hge, env3, hv0_3, hv5_3, hv6_3, hblksSub⟩
      · -- `I.code.size < initLen`: both revert empty
        have hx : (((initArgsSpec P (specHost initLen creations) dec k).run {}).run).exec I w =
            some (.error (.revert ByteArray.empty)) := by
          unfold initArgsSpec
          rw [exec_bind_ok hpayOk, exec_bind_ok hctxOwn, exec_bind_ok hctxSz]
          simp only [hlt, ↓reduceIte]
          exact exec_bind_exit (by simp [go_liftHost, Fe.M.exec_revert])
        rw [hx]
        exact hexit _ _ ⟨_, rfl, .revert ByteArray.empty⟩
      · -- `initLen ≤ I.code.size`: step `bSub` (`usubo`)
        have hSubBody : ∀ bo, ExecBody S I env3
            [⟨[(v10, t10), (v11, t11)], .base (.ovf .usubo (.var v6) (.var v5))⟩] st1 bo →
            ∃ env4, bo = .cont env4 st1 ∧
              env4[v0]? = some (.ptr st.blocks.size 0) ∧
              env4[v5]? = some (.int 256 initLen) ∧
              env4[v10]? = some (.int 256 (I.code.size - initLen)) ∧
              env4[v11]? = some (.int 1 0) := by
          intro bo hbd
          rcases body_cons rfl hbd with ⟨valsS, stS, envS, hiS, hbvS, hrS⟩ | ⟨_, hiS, -⟩ | ⟨hiS, -⟩ <;>
            rw [step_usubo_noovf hv6_3 hv5_3 hcode hge] at hiS <;> cases hiS
          have heS : envS = (env3.insert v10 (.int 256 (I.code.size - initLen))).insert v11 (.int 1 0) := by
            unfold bindVals at hbvS
            simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and] at hbvS
            split at hbvS
            · simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
                List.foldl_nil, Option.some.injEq] at hbvS
              exact hbvS.symm
            · cases hbvS
          subst heS
          cases hrS
          refine ⟨_, rfl, ?_, ?_, ?_, Std.TreeMap.getElem?_insert_self⟩
          · rw [insert_ne h11_0, insert_ne h10_0, hv0_3]
          · rw [insert_ne h11_5, insert_ne h10_5, hv5_3]
          · rw [insert_ne h11_10, Std.TreeMap.getElem?_insert_self]
        have hAfterSub : ∃ env4,
            env4[v0]? = some (.ptr st.blocks.size 0) ∧
            env4[v5]? = some (.int 256 initLen) ∧
            env4[v10]? = some (.int 256 (I.code.size - initLen)) ∧
            ExecBlocks S I f env4 (some bSub) bDec st1 o := by
          have henS : ∀ body term, Fe.Sonatina.H.enter S.module.structs env3 (some bLen) ⟨idSub, [], body, term⟩ = some env3 :=
            fun _ _ => rfl
          cases hblksSub with
          | goto hb' he' hbd ht hr =>
            rw [hfbSub] at hb'; cases hb'; rw [henS _ _] at he'; cases he'
            obtain ⟨env4, hbo, hv0_4, hv5_4, hv10_4, hv11_4⟩ := hSubBody _ hbd
            cases hbo
            simp only [stepTerm, evalOp, hv11_4, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
              Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, bne_self_eq_false,
              Fe.Sonatina.H.TRes.goto.injEq] at ht
            subst ht
            exact ⟨_, hv0_4, hv5_4, hv10_4, hr⟩
          | ret hb' he' hbd ht =>
            rw [hfbSub] at hb'; cases hb'; rw [henS _ _] at he'; cases he'
            obtain ⟨env4, hbo, _, _, _, hv11_4⟩ := hSubBody _ hbd; cases hbo
            simp [stepTerm, evalOp, hv11_4, Fe.Sonatina.H.Val.isScalar] at ht
          | halt hb' he' hbd ht =>
            rw [hfbSub] at hb'; cases hb'; rw [henS _ _] at he'; cases he'
            obtain ⟨env4, hbo, _, _, _, hv11_4⟩ := hSubBody _ hbd; cases hbo
            simp [stepTerm, evalOp, hv11_4, Fe.Sonatina.H.Val.isScalar] at ht
          | bodyHalt hb' he' hbd =>
            rw [hfbSub] at hb'; cases hb'; rw [henS _ _] at he'; cases he'
            obtain ⟨_, hbo, _, _, _, _⟩ := hSubBody _ hbd; cases hbo
        obtain ⟨env4, hv0_4, hv5_4, hv10_4, hblksDec⟩ := hAfterSub
        -- Now step `bDec`: obj.proj, obj.store, call gDec, takeExtracts, initTailOk!
        obtain ⟨hrange1, hrel2, hvrObj⟩ :=
          alloc_store_codeArgs hlu hrel hinit (addr := addr) (fresh := fresh) hflen target
        set blk := st.blocks.size
        set st2 := st1.write (.at blk 0) (Fe.Sonatina.H.Val.int 256 initLen).cells
        set G1 : W := { structs := S.module.structs, objs := [⟨0, blk, codeArgsClass, .struct layout⟩] }
        set s1 : InterpState := { cells := #[some (.agg #[.int initLen])], tys := #[target] }
        have hProjStep : stepInst S.ctx I env4 st1 (.objProj (.struct layout) (.var v0) [.imm 256 0]) =
            .ok [.ptr blk 0] st1 := by
          have hgep : Fe.Sonatina.H.gepOffset S.module.structs st1.word (.ptr (.struct layout))
              [.int 256 0, .int 256 0] = some 0 := by
            simp [Fe.Sonatina.H.gepOffset, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
              Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hlu]
          simp [stepInst, Fe.Sonatina.H.HSection.ctx, evalOp, hv0_4, Fe.Sonatina.H.Val.isScalar, hgep]
        have hStoreStep : stepInst S.ctx I (env4.insert v15 (.ptr blk 0)) st1
            (.objStore (.int 256) (.var v15) (.var v5)) = .ok [] st2 := by
          have hv5_5 : (env4.insert v15 (.ptr blk 0))[v5]? = some (.int 256 initLen) := by
            rw [insert_ne h15_5, hv5_4]
          have hw256 : 256 ∈ Fe.Sonatina.H.widths := by decide
          simp [stepInst, Fe.Sonatina.H.HSection.ctx, evalOp, hv5_5,
            Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.Val.fitsIn,
            Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hw256, hrange1, blk, st1, st2]
          exact hinit
        have hDecArgsEval : ([Fe.Sonatina.Operand.var v0, .imm 256 0, .var v10].mapM
            (evalOp (env4.insert v15 (.ptr blk 0)))) =
            some [.ptr blk 0, .int 256 0, .int 256 (I.code.size - initLen)] := by
          have hv0_5 : (env4.insert v15 (.ptr blk 0))[v0]? = some (.ptr blk 0) := by
            rw [insert_ne h15_0, hv0_4]
          have hv10_5 : (env4.insert v15 (.ptr blk 0))[v10]? = some (.int 256 (I.code.size - initLen)) := by
            rw [insert_ne h15_10, hv10_4]
          simp [evalOp, hv0_5, hv10_5]
        have hDecArgsRel : ArgsRel G1 s1 rDec #[.ref (.cell 0 []), .int 0, .int (I.code.size - initLen)] #[]
            [.ptr blk 0, .int 256 0, .int 256 (I.code.size - initLen)] := by
          refine ⟨by simp [hDecArity], by simp [hDecParams], ?_, fun _ _ h => by simp at h⟩
          intro j p x hp hx
          rw [hDecParams] at hp
          rcases j with _ | _ | _ | j
          · simp at hp hx; subst hp hx
            exact ⟨.ref (.cell 0 []), rfl, hvrObj⟩
          · simp at hp hx; subst hp hx
            exact ⟨.int 0, rfl, ⟨rfl, by simp [Sem.IntTy.pattern], by decide,
              by simp [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max]⟩⟩
          · simp at hp hx; subst hp hx
            have hremLt : I.code.size - initLen < 2 ^ 256 := by omega
            refine ⟨.int (I.code.size - initLen), rfl, ⟨rfl, ?_, by decide, ?_⟩⟩
            · simp only [Sem.IntTy.pattern]
              have hcast : (I.code.size : Int) - (initLen : Int) = ((I.code.size - initLen : Nat) : Int) := by omega
              have hmod : (((I.code.size - initLen : Nat) : Int) % ((2 ^ 256 : Nat) : Int)) =
                  ((I.code.size - initLen : Nat) : Int) :=
                Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hremLt)
              rw [hcast, hmod, Int.toNat_natCast]
            · simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq]
              have hcast : (I.code.size : Int) - (initLen : Int) = ((I.code.size - initLen : Nat) : Int) := by omega
              rw [hcast]
              exact ⟨Int.natCast_nonneg _, by
                have hlt : ((I.code.size - initLen : Nat) : Int) < ((2 ^ 256 : Nat) : Int) := Int.ofNat_lt.mpr hremLt
                norm_num at hlt ⊢; omega⟩
          · simp at hp
        have hDecCheck := checkFnB_of_checkFnsB hDecCf (mem_closureP P S.module fns rDec) (FnRec.isHeap_of_func? hDecFunc)
        -- Spec prefix up to `callFunc dec.decode`
        have hSpecDecPrefix :
            (((initArgsSpec P (specHost initLen creations) dec k).run {}).run).exec I w =
            (((do let v ← callFunc P (specHost initLen creations) dec.decode
                    #[.ref (.cell 0 []), .int 0, .int (I.code.size - initLen)] #[]
                  match v with
                  | .agg fields => do
                    let args ← P.contract.init.argFields.mapM fun field =>
                      expectSome s!"init: no field {field} of the decoded arguments" fields[field]?
                    k args
                  | _ => malformed "decoded constructor arguments are no tuple" :
                    InterpM Fe.EVM.Env World β).run s1).run).exec I w := by
          have hnotlt : ¬ (I.code.size < initLen) := by omega
          unfold initArgsSpec
          simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hpayOk,
            hctxOwn, hctxSz, hnotlt, ↓reduceIte, codeArgsValue_eq hcaTy,
            StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
          rw [callFunc_materialize_param0 hMat]
        -- Helper: run the first 3 instructions of `bDec` (`obj.proj`, `obj.store`, `call gDec`)
        have hDecBody : ∀ bo, ExecBody S I env4
            (⟨[(v15, t15)], .objProj (.struct layout) (.var v0) [.imm 256 0]⟩ ::
             ⟨[], .objStore (.int 256) (.var v15) (.var v5)⟩ ::
             ⟨[(vMsg, tMsg)], .base (.call gDec [.var v0, .imm 256 0, .var v10])⟩ :: rest) st1 bo →
            (∃ vals st3 env5,
              ExecFunc S I gDec [.ptr blk 0, .int 256 0, .int 256 (I.code.size - initLen)] st2 (.ret vals st3) ∧
              bindVals S.module.structs (env4.insert v15 (.ptr blk 0)) [(vMsg, tMsg)] vals = some env5 ∧
              ExecBody S I env5 rest st3 bo) ∨
            (∃ out', bo = .halt out' ∧
              ExecFunc S I gDec [.ptr blk 0, .int 256 0, .int 256 (I.code.size - initLen)] st2 (.halt out')) := by
          intro bo hbd
          cases hbd with
          | step hiP hbvP hrP =>
            rw [hProjStep] at hiP; cases hiP
            have heP := bindVals_one hbvP; subst heP
            cases hrP with
            | step hiSt hbvSt hrSt =>
              rw [hStoreStep] at hiSt; cases hiSt
              have heSt := bindVals_nil hbvSt; subst heSt
              cases hrSt with
              | step hiC => simp [stepInst] at hiC
              | exit hiC => simp [stepInst] at hiC
              | ub hiC => simp [stepInst] at hiC
              | alloca hsi => cases hsi
              | objAlloc hsi => cases hsi
              | malloc hsi => cases hsi
              | exhausted hsi => cases hsi
              | call hsi ha hc hbvC hrC =>
                cases hsi
                rw [hDecArgsEval] at ha; cases ha
                exact .inl ⟨_, _, _, hc, hbvC, hrC⟩
              | callHalt hsi ha hc =>
                cases hsi
                rw [hDecArgsEval] at ha; cases ha
                exact .inr ⟨_, rfl, hc⟩
            | exit hiSt => rw [hStoreStep] at hiSt; cases hiSt
            | ub hiSt => rw [hStoreStep] at hiSt; cases hiSt
            | alloca hsi => cases hsi
            | objAlloc hsi => cases hsi
            | malloc hsi => cases hsi
            | exhausted hsi => cases hsi
            | call hsi => cases hsi
            | callHalt hsi => cases hsi
          | exit hiP => rw [hProjStep] at hiP; cases hiP
          | ub hiP => rw [hProjStep] at hiP; cases hiP
          | alloca hsi => cases hsi
          | objAlloc hsi => cases hsi
          | malloc hsi => cases hsi
          | exhausted hsi => cases hsi
          | call hsi => cases hsi
          | callHalt hsi => cases hsi
        obtain ⟨bo, hbd, hbt⟩ := blockTail_of_blocks hfbDec hblksDec
        rcases hDecBody bo hbd with ⟨vals, st3, env5, hcDecRun, hbvMsg, hRest⟩ | ⟨out', rfl, hcDecHalt⟩
        · -- `gDec` returned `vals, st3`
          have hsymDec := recOf_symbol hrDec
          rw [← hsymDec] at hcDecRun
          have hDecBd : budgetOf (computeBudgets P S.module (closureP P S.module fns rDec)) rDec.symbol > 0 →
              G1.req0 + G1.spent + budgetOf (computeBudgets P S.module (closureP P S.module fns rDec)) rDec.symbol <
                Fe.Sonatina.H.heapBudget := fun _ => by simpa [G1] using hDecBud
          obtain ⟨G2, vDec, s2, w2, hG2, hsp2, _, hretDecTo, hvrDec, hrel3⟩ :=
            (funcSimB (regionLen := initLen) (creations := creations) hDecCf hDecCheck hDecFunc hcDecRun hDecBd hDecArgsRel.toB (fun _ i a _ ha ref href => by cases i with | zero => simp at ha; subst ha; cases href; rfl | succ i1 => cases i1 with | zero => simp at ha; subst ha; cases href | succ i2 => cases i2 with | zero => simp at ha; subst ha; cases href | succ _ => simp at ha) hrel2).1 vals st3 rfl
          rw [hretDec] at hvrDec
          have hvals1 : ∃ vH, vals = [vH] ∧ env5 = (env4.insert v15 (.ptr blk 0)).insert vMsg vH := by
            unfold bindVals at hbvMsg
            cases vals with
            | nil => simp at hbvMsg
            | cons vh vt =>
              cases vt with
              | cons _ _ => simp at hbvMsg
              | nil =>
                simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and] at hbvMsg
                split at hbvMsg
                · simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons,
                    List.foldl_nil, Option.some.injEq] at hbvMsg
                  exact ⟨vh, rfl, hbvMsg.symm⟩
                · cases hbvMsg
          obtain ⟨vH, rfl, rfl⟩ := hvals1
          cases vDec with
          | agg fields =>
            cases vH with
            | agg hvs =>
              have hfr : FieldsRel G2 s2 cs fields.toList hvs := hvrDec
              obtain ⟨args, hMapArgs, hArgsSz, hArgsGet⟩ :=
                argFields_mapM_exec (ρ := Fe.EVM.Env) (σ := World) hfr hArgFieldsOk
              obtain ⟨env6, hTailBody, _, _, hExRel⟩ := extractConst_body (b := 0) (off := 0) hEx hfr
                Std.TreeMap.getElem?_insert_self (fun _ h => by simp at h) hRest
              have hG2used : G2.req0 + G2.spent ≤ budgetOf (computeBudgets P S.module (closureP P S.module fns rDec)) rDec.symbol := by
                have hrq : G2.req0 = G1.req0 := hG2.2.2.2.2.1
                simp only [G1] at hrq hsp2
                omega
              have hDecExec := callFunc_returnsTo hretDecTo
              have hFullEq :
                  (((initArgsSpec P (specHost initLen creations) dec k).run {}).run).exec I w =
                  (((k args).run s2).run).exec I w2 := by
                rw [hSpecDecPrefix, exec_bind_ok hDecExec]
                simp only [hMapArgs, pure_bind]
              rw [hFullEq]
              exact htail hTail hTailBody hbt hrel3 hG2used
                (fun fIdx v c hf => by
                  obtain ⟨fv, hv, h1, h2, h3⟩ := hExRel fIdx v c (List.mem_of_find?_eq_some hf)
                  exact ⟨fv, hv, by simpa using h1, h2, h3⟩)
                hArgsGet hArgsSz
            | _ => simp [ValRel] at hvrDec
          | _ => simp [ValRel] at hvrDec
        · -- `gDec` halted
          have hsymDec := recOf_symbol hrDec
          rw [← hsymDec] at hcDecHalt
          have hDecBd : budgetOf (computeBudgets P S.module (closureP P S.module fns rDec)) rDec.symbol > 0 →
              G1.req0 + G1.spent + budgetOf (computeBudgets P S.module (closureP P S.module fns rDec)) rDec.symbol <
                Fe.Sonatina.H.heapBudget := fun _ => by simpa [G1] using hDecBud
          obtain ⟨e', hexit', hm⟩ :=
            (funcSimB (regionLen := initLen) (creations := creations) hDecCf hDecCheck hDecFunc hcDecHalt hDecBd hDecArgsRel.toB (fun _ i a _ ha ref href => by cases i with | zero => simp at ha; subst ha; cases href; rfl | succ i1 => cases i1 with | zero => simp at ha; subst ha; cases href | succ i2 => cases i2 with | zero => simp at ha; subst ha; cases href | succ _ => simp at ha) hrel2).2 _ rfl quietB_nil
          rw [hbt.of_halt, hSpecDecPrefix, exec_bind_exit (callFunc_exitsWith hexit')]
          exact hexit _ _ hm
    · -- Payment guard reverted
      have hx : (((initArgsSpec P (specHost initLen creations) dec k).run {}).run).exec I w =
          some (.error (.revert ByteArray.empty)) := by
        unfold initArgsSpec
        exact exec_bind_exit hpayRev
      rw [hx]
      exact hexit _ _ ⟨_, rfl, .revert ByteArray.empty⟩

/-- Simulation of `initAbiFull?` against `initBodyFull`. -/
theorem initAbiFull_sim {P : Program} {fns : List FnRec} {abi : String} {user : Bool}
    {S : HSection} {I : ExecutionEnv} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    (hp : initPlanOkFull P = true)
    (h : initAbiFull? P S.module fns abi = some user)
    (he : ExecFunc S I abi [] st o)
    (hrel : StRel ({ structs := S.module.structs } : W) {} w st)
    (initLen : Nat) (hown : P.contract.init.decode.isSome → S.symbols.lookup "." = some (0, initLen))
    (hinit : initLen < 2 ^ 256) (hcode : I.code.size < 2 ^ 256)
    (creations : List (String × ByteArray)) :
    (∀ vs st', o = .ret vs st' → ∃ s' w',
      (((initBodyFull P (specHost initLen creations)).run {}).run).exec I w = some (.ok (.ok ((), s'), w')) ∧
      WorldRel w' st') ∧
    (∀ out, o = .halt out → ∃ e,
      (((initBodyFull P (specHost initLen creations)).run {}).run).exec I w = some (.error e) ∧ OutMatches out e) := by
  have heffOk : P.contract.init.effects.toList.all (armEffectOk P) = true := by
    simp only [initPlanOkFull, Bool.and_eq_true] at hp; exact hp.1.2
  unfold initAbiFull? at h
  cases hdec : P.contract.init.decode with
  | none =>
    rw [hdec] at h
    unfold initAbiNoDec? at h
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bC, hstart, htail⟩ := Option.bind_eq_some_iff.mp h
    cases hfb : f.block? bC with
    | none => simp [hfb] at htail
    | some blk =>
      rw [hfb] at htail
      rcases blk with ⟨id, phis, stmts, term⟩
      cases phis with
      | cons _ _ => simp at htail
      | nil =>
        cases he with
        | mk hf' hb0 he0 hblks =>
          rw [hf] at hf'; cases hf'
          have hpay := exec_payGuard (I := I) P.contract.init.payable initLen creations {} w
          rcases entryStart_run hstart hb0 hblks with ⟨hnp, hcv, rfl⟩ | ⟨hcv, env₁, prev₁, hrunC⟩
          · -- Payment guard reverted
            have hx : (((payGuard P.contract.init.payable (specHost initLen creations)).run {}).run).exec I w =
                some (.error (.revert .empty)) := by rw [hpay]; simp [hnp, hcv]
            refine ⟨fun _ _ h => (nomatch h), fun out h => ?_⟩
            cases h
            refine ⟨.revert .empty, ?_, ⟨_, rfl, .revert .empty⟩⟩
            unfold initBodyFull
            exact exec_bind_exit hx
          · -- Payment passed, run block `bC`
            have hpayOk : (((payGuard P.contract.init.payable (specHost initLen creations)).run {}).run).exec I w =
                some (.ok (.ok ((), {}), w)) := by
              simp only [hpay,
                show ¬(P.contract.init.payable = false ∧ I.weiValue.toNat ≠ 0) from fun ⟨h1, h2⟩ => h2 (hcv h1),
                ite_false]
            have hbodyEq :
                (((initBodyFull P (specHost initLen creations)).run {}).run).exec I w =
                (((do let effs ← entryEffects P (specHost initLen creations) P.contract.init.effects
                      let _ ← callFunc P (specHost initLen creations) P.contract.init.func #[] effs
                      pure () : InterpM Fe.EVM.Env World Unit).run {}).run).exec I w := by
              unfold initBodyFull
              simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hpayOk, hdec,
                StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
            have hen : Fe.Sonatina.H.enter S.module.structs env₁ prev₁ ⟨id, [], stmts, term⟩ = some env₁ := rfl
            cases hrunC with
            | goto hb' hen' hbd ht _ =>
              rw [hfb] at hb'; cases hb'; rw [hen] at hen'; cases hen'
              obtain ⟨htermEq, _, _⟩ := initTail_body_sim (P := P) (S := S) (I := I) (regionLen := initLen)
                (creations := creations) (fields := #[]) (args := #[]) heffOk htail hbd hrel (by simp)
                (fun _ _ _ hf' => by simp at hf') (fun hd' => by simp [hdec] at hd') (by simp [hdec])
              subst htermEq; simp [stepTerm] at ht
            | ret hb' hen' hbd ht =>
              rw [hfb] at hb'; cases hb'; rw [hen] at hen'; cases hen'
              obtain ⟨htermEq, hcont, _⟩ := initTail_body_sim (P := P) (S := S) (I := I) (regionLen := initLen)
                (creations := creations) (fields := #[]) (args := #[]) heffOk htail hbd hrel (by simp)
                (fun _ _ _ hf' => by simp at hf') (fun hd' => by simp [hdec] at hd') (by simp [hdec])
              subst htermEq; simp [stepTerm] at ht; subst ht
              refine ⟨fun _ _ h => ?_, fun _ h => (nomatch h)⟩
              cases h
              rw [hbodyEq]
              exact hcont _ _ rfl
            | halt hb' hen' hbd ht =>
              rw [hfb] at hb'; cases hb'; rw [hen] at hen'; cases hen'
              obtain ⟨htermEq, _, _⟩ := initTail_body_sim (P := P) (S := S) (I := I) (regionLen := initLen)
                (creations := creations) (fields := #[]) (args := #[]) heffOk htail hbd hrel (by simp)
                (fun _ _ _ hf' => by simp at hf') (fun hd' => by simp [hdec] at hd') (by simp [hdec])
              subst htermEq; simp [stepTerm] at ht
            | bodyHalt hb' hen' hbd =>
              rw [hfb] at hb'; cases hb'; rw [hen] at hen'; cases hen'
              obtain ⟨_, _, hhalt⟩ := initTail_body_sim (P := P) (S := S) (I := I) (regionLen := initLen)
                (creations := creations) (fields := #[]) (args := #[]) heffOk htail hbd hrel (by simp)
                (fun _ _ _ hf' => by simp at hf') (fun hd' => by simp [hdec] at hd') (by simp [hdec])
              refine ⟨fun _ _ h => (nomatch h), fun _ h => ?_⟩
              cases h
              rw [hbodyEq]
              exact hhalt _ rfl
  | some dec =>
    rw [hdec] at h
    have hcaTy : codeArgsTyOk P dec.inputTy = true := by
      simp only [initPlanOkFull, Bool.and_eq_true, hdec] at hp; exact hp.2
    have hspec : (initBodyFull P (specHost initLen creations) : InterpM Fe.EVM.Env World Unit) =
        initArgsSpec P (specHost initLen creations) dec (fun args => do
          let effects ← entryEffects P (specHost initLen creations) P.contract.init.effects
          let _ ← callFunc P (specHost initLen creations) P.contract.init.func args effects
          pure ()) := by
      unfold initBodyFull initArgsSpec
      dsimp only
      rw [hdec]
      rfl
    rw [hspec]
    refine initArgs_sim (Post := fun o x => (∀ vs st', o = .ret vs st' → ∃ s' w',
        x = some (.ok (.ok ((), s'), w')) ∧ WorldRel w' st') ∧
        (∀ out, o = .halt out → ∃ e, x = some (.error e) ∧ OutMatches out e))
      hcaTy h he hrel initLen (hown (by simp [hdec])) hinit hcode creations _
      (fun out e hm => ⟨fun _ _ h => (nomatch h), fun _ h => by cases h; exact ⟨e, rfl, hm⟩⟩) ?_
    intro f ex stmts term used id env bo G s' w' st' fields args htl hbd hbt hrel' hused hex hargs hsz
    obtain ⟨rfl, hcont, hhalt⟩ := initTail_body_sim (P := P) (S := S) (I := I) (regionLen := initLen)
      (creations := creations) (fields := fields) (args := args) heffOk htl hbd hrel' hused hex
      (fun _ j fIdx hj => hargs j fIdx hj) (by simp [hdec, hsz])
    rcases hbt with ⟨_, _, _, -, ht, -⟩ | ⟨env₁, st₁, vals, rfl, ht, rfl⟩ | ⟨_, _, _, -, ht, -⟩ | ⟨out, rfl, rfl⟩
    · simp [stepTerm] at ht
    · exact ⟨fun _ _ h => by cases h; exact hcont _ _ rfl, fun _ h => (nomatch h)⟩
    · simp [stepTerm] at ht
    · exact ⟨fun _ _ h => (nomatch h), fun _ h => by cases h; exact hhalt _ rfl⟩

/-- Full init section simulation (B1 root + `initAbiFull?`). -/
theorem initSectionFull_sim {P : Program} {M : HModule} {entry : String} {fns : List FnRec}
    (hok : initOkFull P M entry fns = true) {e : String} (he : initEmbed? M entry = some e)
    {syms : List (String × Nat × Nat)} {off size : Nat} (hsym : syms.lookup e = some (off, size))
    {I : ExecutionEnv} {w : World} {st : Fe.Sonatina.H.State} {out : Fe.Sonatina.H.Outcome}
    (hd : ExecFunc ⟨M, entry, syms⟩ I entry [] st (.halt out))
    (hrel : StRel ({ structs := M.structs } : W) {} w st)
    (initLen : Nat) (hown : P.contract.init.decode.isSome → syms.lookup "." = some (0, initLen))
    (hinit : initLen < 2 ^ 256) (hcode : I.code.size < 2 ^ 256)
    (creations : List (String × ByteArray)) :
    (∃ s' w' hw, out = .ends (.error (.stop (I.code.readWithPadding off size) hw)) ∧ WorldEq w' hw ∧
        (((initBodyFull P (specHost initLen creations)).run {}).run).exec I w = some (.ok (.ok ((), s'), w'))) ∨
      (∃ e', (((initBodyFull P (specHost initLen creations)).run {}).run).exec I w = some (.error e') ∧
        OutMatches out e') := by
  simp only [initOkFull, Bool.and_eq_true] at hok
  obtain ⟨hplan, hok⟩ := hok
  unfold initEmbed? at he
  cases hf : M.func? entry with
  | none => simp [hf] at hok
  | some f =>
    simp only [hf, Option.bind_some] at hok he
    cases hr : initRoot? f with
    | none => simp [hr] at hok
    | some p =>
      rcases p with ⟨abi, e'⟩
      simp only [hr, Option.map_some, Option.some.injEq] at hok he
      subst e'
      simp only [Bool.and_eq_true] at hok
      obtain ⟨_, habiOk⟩ := hok
      cases habi : initAbiFull? P M fns abi with
      | none => simp [habi] at habiOk
      | some user =>
        obtain ⟨b, id, x, y, tx, ty, hp, hb, hxy⟩ := initRoot?_some hr
        obtain ⟨e₀, env, he₀, hr0⟩ := func_mk hf hd
        have hr1 := prologue_run hp he₀ hr0
        have hsA : ∀ (env : HEnv) (st : Fe.Sonatina.H.State),
            stepInst (HSection.ctx ⟨M, entry, syms⟩) I env st (.base (.symAddr e)) = .ok [.int 256 off] st := by
          intro env st; simp [stepInst, HSection.ctx, hsym]
        have hsS : ∀ (env : HEnv) (st : Fe.Sonatina.H.State),
            stepInst (HSection.ctx ⟨M, entry, syms⟩) I env st (.base (.symSize e)) = .ok [.int 256 size] st := by
          intro env st; simp [stepInst, HSection.ctx, hsym]
        have htail : ∀ {env : HEnv} {st' : Fe.Sonatina.H.State} {bo : BOut},
            ExecBody ⟨M, entry, syms⟩ I env [⟨[(x, tx)], .base (.symAddr e)⟩,
              ⟨[(y, ty)], .base (.symSize e)⟩] st' bo →
            ∃ env', env'[x]? = some (.int 256 off) ∧ env'[y]? = some (.int 256 size) ∧ bo = .cont env' st' := by
          intro env st' bo hbd
          rcases body_cons rfl hbd with ⟨vals, st1, env1, hi, hbv, hr2⟩ | ⟨e1, hi, -⟩ | ⟨hi, -⟩ <;>
            rw [hsA] at hi <;> cases hi
          obtain rfl := bindVals_one hbv
          rcases body_cons rfl hr2 with ⟨vals, st2, env2, hi, hbv, hr3⟩ | ⟨e2, hi, -⟩ | ⟨hi, -⟩ <;>
            rw [hsS] at hi <;> cases hi
          obtain rfl := bindVals_one hbv
          cases hr3
          exact ⟨_, by rw [insert_ne hxy.symm, Std.TreeMap.getElem?_insert_self], Std.TreeMap.getElem?_insert_self, rfl⟩
        rcases blocks_noPhis hb rfl hr1 with ⟨env₂, st₂, d, hbody, ht, _⟩ | ⟨env₂, st₂, vals, hbody, ht, _⟩ |
            ⟨env₂, st₂, out', hbody, ht, ho⟩ | ⟨out', hbody, ho⟩
        · rcases body_call hbody with ⟨vs, vals, st', env'', hvs, hc, hbv, hr'⟩ | ⟨vs, out'', hvs, hc, ho'⟩
          · obtain ⟨env''', h1, h2, ho'⟩ := htail hr'
            cases ho'
            simp [stepTerm, evalOp, h1, h2, Fe.Sonatina.H.Val.isScalar] at ht
          · cases ho'
        · rcases body_call hbody with ⟨vs, vals, st', env'', hvs, hc, hbv, hr'⟩ | ⟨vs, out'', hvs, hc, ho'⟩
          · obtain ⟨env''', h1, h2, ho'⟩ := htail hr'
            cases ho'
            simp [stepTerm, evalOp, h1, h2, Fe.Sonatina.H.Val.isScalar] at ht
          · cases ho'
        · cases ho
          rcases body_call hbody with ⟨vs, vals, st', env'', hvs, hc, hbv, hr'⟩ | ⟨vs, out'', hvs, hc, ho'⟩
          · obtain ⟨env''', h1, h2, ho'⟩ := htail hr'
            cases ho'
            simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs; subst hvs
            obtain ⟨s', w', hx, hw⟩ :=
              (initAbiFull_sim hplan habi hc hrel initLen hown hinit hcode creations).1 _ _ rfl
            simp only [stepTerm, evalOp, h1, h2, Fe.Sonatina.H.Val.isScalar, Bool.and_self, ↓reduceIte,
              Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.TRes.halt.injEq] at ht
            exact .inl ⟨s', w', _, ht.symm, hw, hx⟩
          · cases ho'
        · cases ho
          rcases body_call hbody with ⟨vs, vals, st', env'', hvs, hc, hbv, hr'⟩ | ⟨vs, out'', hvs, hc, ho'⟩
          · obtain ⟨_, _, _, ho'⟩ := htail hr'; cases ho'
          · cases ho'
            simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs; subst hvs
            obtain ⟨e'', hx, hm⟩ :=
              (initAbiFull_sim hplan habi hc hrel initLen hown hinit hcode creations).2 _ rfl
            exact .inr ⟨e'', hx, hm⟩

theorem init_full_exec_ok {P : Program} (hp : initPlanOkFull P = true) {initLen runtimeLen : Nat}
    {creations : List (String × ByteArray)} {args runtime : ByteArray} {w w' : World} {s' : InterpState}
    (hb : (((initBodyFull P (specHost initLen creations)).run {}).run).exec I w.reserved = some (.ok (.ok ((), s'), w'))) :
    ((feModel P initLen runtimeLen creations).init args >>= fun tail => pure (runtime ++ tail)).exec I w =
      some (.ok (runtime, w')) := by
  simp only [feModel, bind_assoc, Fe.M.exec_bind, exec_reserve, initEntry_full_eq hp, exec_bind_ok hb]
  simp

theorem init_full_exec_exit {P : Program} (hp : initPlanOkFull P = true) {initLen runtimeLen : Nat}
    {creations : List (String × ByteArray)} {args runtime : ByteArray} {w : World} {e : Exit World}
    (hb : (((initBodyFull P (specHost initLen creations)).run {}).run).exec I w.reserved = some (.error e)) :
    ((feModel P initLen runtimeLen creations).init args >>= fun tail => pure (runtime ++ tail)).exec I w =
      some (.error e) := by
  simp only [feModel, bind_assoc, Fe.M.exec_bind, exec_reserve, initEntry_full_eq hp, exec_bind_exit hb]

/-- **B1, B2, and B3 against `HRefinesDeployFe`**: the init section `initOkFull` accepts refines the model's
    deployment of `P`. -/
theorem initOkFull_deploy {P : Program} {M : HModule} {entry er : String} {fns : List FnRec}
    (hok : initOkFull P M entry fns = true) {e : String} (he : initEmbed? M entry = some e)
    {si sr : List (String × Nat × Nat)} {off size : Nat} (hsym : si.lookup e = some (off, size))
    {creation runtime : ByteArray} (hread : ∀ args, (creation ++ args).readWithPadding off size = runtime)
    (initLen runtimeLen : Nat) (hown : P.contract.init.decode.isSome → si.lookup "." = some (0, initLen))
    (hinit : initLen < 2 ^ 256) (creations : List (String × ByteArray)) (validArgs : ByteArray → Prop)
    (admits : ExecutionEnv → Prop) (hadm : ∀ I, admits I → I.code.size < 2 ^ 256) :
    HRefinesDeployFe (Object.ofModule M entry er si sr) (feModel P initLen runtimeLen creations) creation runtime
      validArgs admits := by
  have hp : initPlanOkFull P = true := by
    simp only [initOkFull, Bool.and_eq_true] at hok; exact hok.1
  intro I σ A feed args out _ hc _ _ had hd
  have hrel : StRel ({ structs := M.structs } : W) {} (World.init σ A feed).reserved
      (Fe.Sonatina.H.State.init (World.init σ A feed)) :=
    StRel.initWith M.structs σ A feed
  rcases initSectionFull_sim (I := I) hok he hsym hd hrel initLen hown hinit (hadm I had) creations with
      ⟨s', w', hw, rfl, hweq, hx⟩ | ⟨e', hx, hm⟩
  · refine ⟨_, rfl, ?_⟩
    rw [init_full_exec_ok hp hx, hc, hread]
    exact .ok_stop hweq.1 hweq.2.1 hweq.2.2.2.2
  · obtain ⟨x, rfl, hxe⟩ := hm
    exact ⟨_, rfl, by rw [init_full_exec_exit hp hx]; exact hxe.endsAs⟩

end Sound

end Fe.Link2
