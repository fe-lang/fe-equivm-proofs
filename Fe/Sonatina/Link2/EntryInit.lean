import Fe.Sonatina.Link2.HRun

/-!
# The deployment's entry templates B1 and B2 (`s4/link2/POC-PLAN.md` §3.4 B, tip T3)

The compiler synthesizes the init section's two entry functions (`build_contract_init_root`, `build_contract_init_abi`
in `crates/mir/src/runtime/synthetic.rs`); fe-spec defines what they mean, `initEntry` (`Fe/Sem/Contract.lean`).  These
templates relate the two for an `init` that decodes no argument and a contract with no immutable field (B3, decoding,
needs memory: tip T5).  They are temporary (decision D-C): they go when Fe generates its entry code as ordinary Fe.

- B1, the root function (`initRoot?`): after the prologue, `call abi; x = sym_addr e; y = sym_size e;
  evm_return_code x y`.  It returns the code of the embed `e`; fe-spec's model puts the immutable fields' bytes, none
  here, after the runtime bytes (`feModel`).
- B2, the ABI function (`initAbiOk`): after the prologue, the non-payable guard unless `init` is payable
  (`guard?`), then either the call of the user init's U function on the effect arguments, its record accepted by
  `checkFn`, and `return`; or `return` alone.  The second is the compiler's omission of the call when the contract
  declares no `init` (POC-PLAN §0.1 item 3): fe-spec's `initEntry` always calls `init`'s body, so the template accepts
  the omission only when that body has nothing to do (`emptyBody`: no argument, input or root, no drop flag, an entry
  block with no statement that returns no value), which `callFunc_emptyBody` shows changes nothing.
- The init plan (`initPlanOk`): no decoding, no immutable field, and every effect a contract field in storage or
  transient storage with no partial lane (`effectSlot?`), which `initEntry` passes as `fieldRef` makes it, the slot
  word U passes as an immediate (`effectArgsOk`).

Soundness: `initSection_sim`, every run of the init section's root function halts as fe-spec's `initBody` (the
non-payable check and the call of `init`) ends, `initEntry_eq` puts `initEntry` in that form.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection stepInst stepTerm bindVals evalOp ExecBody
  ExecBlocks ExecFunc BOut FOut)

/-! ## The checks -/

/-- The plan table records `g` as the entry function `kind`. -/
def synthOk (fns : List FnRec) (g : String) (kind : Synthetic) : Bool :=
  match recOf fns g with
  | some r => decide (r.origin = .synthetic kind)
  | none => false

/-- The function's first block, the prologue: no phi, no instruction, `jump b`.  The block `b`. -/
def prologue? (f : HFunc) : Option Nat :=
  match f.blocks.head? with
  | some ⟨_, [], [], .base (.jump b)⟩ => some b
  | _ => none

/-- Block `b` of `f` is `evm_revert 0 0` (`RevertEmpty`), with no phi and no instruction. -/
def revertEmpty (f : HFunc) (b : Nat) : Bool :=
  match f.block? b with
  | some ⟨_, [], [], .base (.evmRevert (.imm 256 0) (.imm 256 0))⟩ => true
  | _ => false

/-- The non-payable guard (`emit_nonpayable_guard`) as block `b` of `f`: `x = evm_call_value; y = eq x 0;
    z = is_zero y; br z bR bC`, no phi, block `bR` reverting with no data.  The block the run goes on in, `bC`. -/
def guard? (f : HFunc) (b : Nat) : Option Nat :=
  match f.block? b with
  | some ⟨_, [], [⟨[(x, _)], .base (.evm .callValue [])⟩, ⟨[(y, _)], .base (.cmp .eq (.var x') (.imm 256 0))⟩,
      ⟨[(z, _)], .base (.isZero (.var y'))⟩], .base (.br (.var z') bR bC)⟩ =>
    if x' = x ∧ y' = y ∧ z' = z ∧ revertEmpty f bR = true then some bC else none
  | _ => none

/-- The block an entry function's own code starts in: after the prologue and, unless the entry is `payable`, the
    non-payable guard. -/
def entryStart? (f : HFunc) (payable : Bool) : Option Nat :=
  (prologue? f).bind fun b => if payable then some b else guard? f b

/-- Where `fieldRef` places contract field `index` when it lies in storage or transient storage in no partial lane: its
    space and its first slot, with no host operation and no cell. -/
def fieldSlot? (P : Program) (index : Nat) : Option (AddressSpace × Nat) :=
  (P.contract.fields[index]?).bind fun field =>
    if (field.space = .storage ∨ field.space = .transient) ∧ field.lane.all (fun l => !l.partial) = true then
      some (field.space, field.slot.val.toNat)
    else none

/-- The place of an entry effect that is a contract field `fieldSlot?` places. -/
def effectSlot? (P : Program) (e : EntryEffect) : Option (AddressSpace × Nat) :=
  match e.source with
  | .contractField index => fieldSlot? P index
  | _ => none

/-- The reference an entry effect `effectSlot?` places is given. -/
def effectRef (P : Program) (e : EntryEffect) : Ref :=
  match effectSlot? P e with
  | some (sp, a) => .host sp a none
  | none => .host .storage 0 none

/-- The effect arguments the entry code passes, by provider. -/
def effectArgs (P : Program) (effects : Array EntryEffect) : Array (Nat × Ref) :=
  effects.map fun e => (e.provider, effectRef P e)

/-- The entry code's effect arguments are plain: whole slots (`effectRef`). -/
theorem effectArgs_ok (P : Program) (effects : Array EntryEffect) : EffectsOk (effectArgs P effects) := by
  intro q ref h
  simp only [effectArgs, Array.mem_map, Prod.mk.injEq] at h
  obtain ⟨e, -, -, rfl⟩ := h
  simp only [effectRef]
  split <;> rfl

/-- The U argument `o` carries the effect argument the U parameter `p` takes: `p` carries the caller's effect of a
    provider as a whole-slot place, and `o` is the immediate slot word of the first effect of `effects` of that
    provider, a contract field `effectSlot?` places in the same space. -/
def effectArgOk (P : Program) (effects : Array EntryEffect) (p : ParamRec) (o : Fe.Sonatina.Operand) : Bool :=
  match p.input, p.cls, o with
  | .effect q, .stateRef sp, .imm bits a =>
    bits == 256 && match (effects.find? (·.provider == q)).bind (effectSlot? P) with
      | some (sp', a') => decide (sp' = sp ∧ a' = a)
      | none => false
  | _, _, _ => false

/-- The U arguments `os` of a call carry the effect arguments of `effects` to the U parameters `ps` of the callee's
    record, one to each (`effectArgOk`). -/
def effectArgsOk (P : Program) (effects : Array EntryEffect) : List ParamRec → List Fe.Sonatina.Operand → Bool
  | [], [] => true
  | p :: ps, o :: os => effectArgOk P effects p o && effectArgsOk P effects ps os
  | _, _ => false

/-- The body of function `f` has nothing to do: no argument, input or root, no drop-flag update, an entry block with no
    statement that returns no value.  A call of it changes nothing (`callFunc_emptyBody`). -/
def emptyBody (P : Program) (f : FuncId) : Bool :=
  match (P.funcs[f]?).bind Func.body? with
  | some b =>
    b.paramCount == 0 && b.inputs.isEmpty && b.roots.isEmpty && b.drops.all (·.updates.isEmpty) &&
      match b.blocks[b.entry]? with
      | some blk => blk.statements.isEmpty && match blk.terminator with
        | .return none => true
        | _ => false
      | none => false
  | none => false

/-- The init plan B1 and B2 cover: no decoding, no immutable field, every effect a contract field `effectSlot?`
    places. -/
def initPlanOk (P : Program) : Bool :=
  P.contract.init.decode.isNone && P.contract.codeSlotCount == 0 &&
    P.contract.init.effects.toList.all fun e => (effectSlot? P e).isSome

/-- The call of the body `func`, from a block of the entry code, against its record: `call g os` with no result, the
    record of `g` lowers `func` from no argument and `checkFns` accepts it with the records its calls reach
    (`closure`), and `os` carries the effect arguments of `effects`. -/
def entryCallOk (P : Program) (M : HModule) (fns : List FnRec) (func : FuncId) (effects : Array EntryEffect)
    (g : String) (os : List Fe.Sonatina.Operand) : Bool :=
  match recOf fns g with
  | some r =>
    let fs := closureP P M fns r
    let B := computeBudgets P M fs
    decide (r.func? = some func) && r.arity == 0 && effectArgsOk P effects r.params os &&
      decide (budgetOf B r.symbol < Fe.Sonatina.H.heapBudget) && checkFnsB B P M fs
  | none => false

/-- B2: the init ABI function `abi` for an init plan `initPlanOk` accepts: after `entryStart?`, a block with no phi
    that calls the user init (`entryCallOk`) and returns, or only returns when `init`'s body has nothing to do
    (`emptyBody`, the compiler's omission of the call).  Whether it calls the user init. -/
def initAbi? (P : Program) (M : HModule) (fns : List FnRec) (abi : String) : Option Bool :=
  (M.func? abi).bind fun f =>
  (entryStart? f P.contract.init.payable).bind fun bC =>
    match f.block? bC with
    | some ⟨_, [], [], .base (.ret [])⟩ => if emptyBody P P.contract.init.func then some false else none
    | some ⟨_, [], [⟨[], .base (.call g os)⟩], .base (.ret [])⟩ =>
      if entryCallOk P M fns P.contract.init.func P.contract.init.effects g os then some true else none
    | _ => none

/-- B1 (no immutable field): the init section's root function, after the prologue, is
    `call abi; x = sym_addr e; y = sym_size e; evm_return_code x y`, with no phi.  The ABI function and the embed. -/
def initRoot? (f : HFunc) : Option (String × String) :=
  (prologue? f).bind fun b =>
    match f.block? b with
    | some ⟨_, [], [⟨[], .base (.call abi [])⟩, ⟨[(x, _)], .base (.symAddr e)⟩, ⟨[(y, _)], .base (.symSize e')⟩],
        .returnCode (.var x') (.var y')⟩ =>
      if e' = e ∧ x' = x ∧ y' = y ∧ x ≠ y then some (abi, e) else none
    | _ => none

/-- The embed whose code the init section's root function `entry` of `M` returns (B1). -/
def initEmbed? (M : HModule) (entry : String) : Option String :=
  ((M.func? entry).bind initRoot?).map (·.2)

/-- B1 and B2: the init section of `M` from its root function `entry` against `P`'s init plan, the plan table's records
    of the two entry functions theirs. -/
def initOk (P : Program) (M : HModule) (entry : String) (fns : List FnRec) : Bool :=
  initPlanOk P && match (M.func? entry).bind initRoot? with
    | some (abi, _) =>
      synthOk fns entry .initRoot && match initAbi? P M fns abi with
        | some user => synthOk fns abi (.initAbi user)
        | none => false
    | none => false

/-! ## fe-spec's side -/

section Spec

variable {ρ σ : Type}

/-- The non-payable check of an entry, unless it is `payable` (`nonPayable`). -/
def payGuard (payable : Bool) (host : Fe.Host.Host ρ σ) : InterpM ρ σ Unit :=
  if !payable then nonPayable host else pure ()

/-- What `initEntry` does for an init plan `initPlanOk` accepts, but for the bytes it returns: the non-payable check
    unless `init` is payable, and the call of `init`'s body on the effect arguments. -/
def initBody (P : Program) (host : Fe.Host.Host ρ σ) : InterpM ρ σ Unit := do
  payGuard P.contract.init.payable host
  let _ ← callFunc P host P.contract.init.func #[] (effectArgs P P.contract.init.effects)
  pure ()

theorem effectSlot?_some {P : Program} {e : EntryEffect} {sp : AddressSpace} {a : Nat}
    (h : effectSlot? P e = some (sp, a)) :
    ∃ index field, e.source = .contractField index ∧ P.contract.fields[index]? = some field ∧
      (field.space = .storage ∨ field.space = .transient) ∧ field.lane.all (fun l => !l.partial) = true ∧
      sp = field.space ∧ a = field.slot.val.toNat := by
  unfold effectSlot? at h
  split at h
  · next index hs =>
    unfold fieldSlot? at h
    cases hf : P.contract.fields[index]? with
    | none => simp [hf] at h
    | some field =>
      simp only [hf, Option.bind_some] at h
      split at h
      · next hc => cases h; exact ⟨index, field, hs, hf, hc.1, hc.2, rfl, rfl⟩
      · cases h
  · cases h

/-- `fieldRef` of a field `fieldSlot?` places: no host operation, no cell. -/
theorem fieldRef_eq {P : Program} {host : Fe.Host.Host ρ σ} {index : Nat} {field : ContractField}
    (hf : P.contract.fields[index]? = some field) (hs : field.space = .storage ∨ field.space = .transient)
    (hl : field.lane.all (fun l => !l.partial) = true) :
    (fieldRef P host index : InterpM ρ σ Ref) = pure (.host field.space field.slot.val.toNat none) := by
  unfold fieldRef
  simp only [hf, expectSome_some, pure_bind]
  cases hl' : field.lane with
  | none => rcases hs with hs | hs <;> simp [hs]
  | some l =>
    rw [hl'] at hl
    simp only [Option.all_some, Bool.not_eq_true'] at hl
    rcases hs with hs | hs <;> simp [hs, hl]

/-- `initEntry` of an init plan `initPlanOk` accepts: `initBody`, then no immutable field's bytes. -/
theorem initEntry_eq {P : Program} (hp : initPlanOk P = true) (host : Fe.Host.Host ρ σ) :
    initEntry P host = (do initBody P host; pure ByteArray.empty) := by
  simp only [initPlanOk, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, List.all_eq_true,
    Array.mem_toList_iff, Option.isSome_iff_exists] at hp
  obtain ⟨⟨hdec, hcs⟩, heff⟩ := hp
  have hforM : ∀ F : ContractField × Nat → InterpM ρ σ PUnit,
      ((P.contract.init.effects.map fun e =>
        ((e.provider, effectRef P e), (none : Option (ContractField × Nat)))).filterMap (·.2)).forM F = pure ⟨⟩ := by
    intro F
    have hfm : (P.contract.init.effects.map fun e =>
        ((e.provider, effectRef P e), (none : Option (ContractField × Nat)))).filterMap (·.2) = #[] := by
      rw [← Array.toList_inj]
      simp [List.filterMap_map]
    rw [hfm]
    simp [Array.forM, Array.foldlM]
  unfold initEntry initBody payGuard effectArgs
  dsimp only
  rw [array_mapM_of (g := fun e => ((e.provider, effectRef P e), (none : Option (ContractField × Nat))))]
  · simp only [pure_bind, hforM]
    simp only [hdec, hcs, Nat.zero_mul, gt_iff_lt, Nat.lt_irrefl, ite_false, pure_bind, bind_assoc, Array.map_map]
    split <;> simp [Function.comp_def]
  · intro e he
    obtain ⟨⟨sp, a⟩, hsl⟩ := heff e he
    obtain ⟨index, field, hsrc, hf, hs, hl, rfl, rfl⟩ := effectSlot?_some hsl
    simp only [hsrc, hf, expectSome_some, pure_bind, fieldRef_eq hf hs hl, effectRef, hsl]
    rcases hs with hs | hs <;> simp [hs]

end Spec

/-! ## H's side -/

section H

open Fe.Sonatina Fe.Sonatina.H

variable {S : HSection} {I : ExecutionEnv}

theorem prologue?_some {f : HFunc} {b : Nat} (h : prologue? f = some b) :
    ∃ id, f.blocks.head? = some ⟨id, [], [], .base (.jump b)⟩ := by
  unfold prologue? at h
  split at h
  · next id b' he => cases h; exact ⟨id, he⟩
  · cases h

/-- A run of a function whose first block is the prologue goes on in the block it jumps to. -/
theorem prologue_run {f : HFunc} {b : Nat} (hp : prologue? f = some b) {e : HBlock} (he : f.blocks.head? = some e)
    {env : HEnv} {st : H.State} {o : FOut} (h : ExecBlocks S I f env none e.id st o) :
    ExecBlocks S I f env (some e.id) b st o := by
  obtain ⟨id, he'⟩ := prologue?_some hp
  rw [he] at he'
  cases he'
  rcases blocks_empty (block?_head he) rfl rfl h with ⟨d, ht, hr⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ <;>
    simp only [stepTerm] at ht <;> cases ht
  exact hr

/-- A block that reverts with no data. -/
theorem revertEmpty_run {f : HFunc} {b : Nat} (hr : revertEmpty f b = true) {env : HEnv} {prev : Option Nat}
    {st : H.State} {o : FOut} (h : ExecBlocks S I f env prev b st o) : o = .halt (.ends (.error (.revert .empty))) := by
  unfold revertEmpty at hr
  split at hr
  · next id hb =>
    rcases blocks_empty hb rfl rfl h with ⟨d, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, ho⟩
    · simp only [stepTerm] at ht
      cases ht
    · simp only [stepTerm] at ht
      cases ht
    · simp only [stepTerm] at ht
      cases ht
      rw [ho]
      rfl
  · cases hr

/-! ### The guard -/

theorem step_callValue (c : H.Ctx) (env : HEnv) (st : H.State) :
    stepInst c I env st (.base (.evm .callValue [])) = .ok [.int 256 I.weiValue.toNat] st := rfl

theorem step_eq0 (c : H.Ctx) {env : HEnv} (st : H.State) {x n : Nat} (h : env[x]? = some (.int 256 n)) :
    stepInst c I env st (.base (.cmp .eq (.var x) (.imm 256 0))) = .ok [.int 1 (if n = 0 then 1 else 0)] st := by
  simp [stepInst, evalOp, h, H.Val.isScalar, H.Val.bits, CmpOp.eval, H.State.word, H.Val.word]

theorem step_isZero (c : H.Ctx) {env : HEnv} (st : H.State) {y b : Nat} (h : env[y]? = some (.int 1 b)) :
    stepInst c I env st (.base (.isZero (.var y))) = .ok [.int 1 (if b = 0 then 1 else 0)] st := by
  simp [stepInst, evalOp, h, H.Val.isScalar, H.State.word, H.Val.word]

theorem guard?_some {f : HFunc} {b bC : Nat} (h : guard? f b = some bC) :
    ∃ id x y z tx ty tz bR, f.block? b = some ⟨id, [], [⟨[(x, tx)], .base (.evm .callValue [])⟩,
      ⟨[(y, ty)], .base (.cmp .eq (.var x) (.imm 256 0))⟩, ⟨[(z, tz)], .base (.isZero (.var y))⟩],
      .base (.br (.var z) bR bC)⟩ ∧ revertEmpty f bR = true := by
  unfold guard? at h
  split at h
  · rename_i id x tx y ty x' z tz y' z' bR bC' hb
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, hr⟩ := hc
      cases h
      exact ⟨_, _, _, _, _, _, _, _, hb, hr⟩
    · cases h
  · cases h

/-- The guard's instructions: the call's value, compared with zero. -/
theorem guard_body {x y z : Nat} {tx ty tz : Ty} {env : HEnv} {st : H.State} {o : BOut}
    (h : ExecBody S I env [⟨[(x, tx)], .base (.evm .callValue [])⟩, ⟨[(y, ty)], .base (.cmp .eq (.var x) (.imm 256 0))⟩,
      ⟨[(z, tz)], .base (.isZero (.var y))⟩] st o) :
    ∃ env', env'[z]? = some (.int 1 (if I.weiValue.toNat = 0 then 0 else 1)) ∧ o = .cont env' st := by
  rcases body_cons rfl h with ⟨vals, st', env', hi, hb, hr⟩ | ⟨e, hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_callValue] at hi <;> cases hi
  obtain rfl := bindVals_one hb
  rcases body_cons rfl hr with ⟨vals, st', env', hi, hb, hr⟩ | ⟨e, hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_eq0 (h := Std.TreeMap.getElem?_insert_self)] at hi <;> cases hi
  obtain rfl := bindVals_one hb
  rcases body_cons rfl hr with ⟨vals, st', env', hi, hb, hr⟩ | ⟨e, hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_isZero (h := Std.TreeMap.getElem?_insert_self)] at hi <;> cases hi
  obtain rfl := bindVals_one hb
  cases hr
  refine ⟨_, ?_, rfl⟩
  rw [Std.TreeMap.getElem?_insert_self]
  by_cases hn : I.weiValue.toNat = 0 <;> simp [hn]

/-- A run through the non-payable guard: a revert with no data when the call moves value, and otherwise the run of the
    block the guard goes on in. -/
theorem guard_run {f : HFunc} {b bC : Nat} (hg : guard? f b = some bC) {env : HEnv} {prev : Option Nat}
    {st : H.State} {o : FOut} (h : ExecBlocks S I f env prev b st o) :
    (I.weiValue.toNat ≠ 0 ∧ o = .halt (.ends (.error (.revert .empty)))) ∨
      (I.weiValue.toNat = 0 ∧ ∃ env', ExecBlocks S I f env' (some b) bC st o) := by
  obtain ⟨id, x, y, z, tx, ty, tz, bR, hb, hr⟩ := guard?_some hg
  rcases blocks_noPhis hb rfl h with ⟨env₂, st₂, d, hbody, ht, hr'⟩ | ⟨env₂, st₂, _, hbody, ht, _⟩ |
      ⟨env₂, st₂, _, hbody, ht, _⟩ | ⟨out, hbody, ho⟩ <;>
    obtain ⟨env', hz, ho'⟩ := guard_body hbody <;> cases ho'
  · simp only [stepTerm, evalOp, hz, H.Val.isScalar, ite_true, H.State.word, H.Val.word, TRes.goto.injEq] at ht
    by_cases hn : I.weiValue.toNat = 0
    · simp only [hn, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false] at ht
      subst ht
      exact .inr ⟨hn, _, hr'⟩
    · simp only [hn, ite_false, ne_eq, one_ne_zero, not_false_eq_true, bne_iff_ne, ite_true] at ht
      subst ht
      exact .inl ⟨hn, revertEmpty_run hr hr'⟩
  · simp [stepTerm, evalOp, hz, H.Val.isScalar] at ht
  · simp [stepTerm, evalOp, hz, H.Val.isScalar] at ht

/-- A run of an entry function from its first block: a revert with no data when the entry is not payable and the call
    moves value (the guard), and otherwise the run of the block its own code starts in. -/
theorem entryStart_run {f : HFunc} {payable : Bool} {bC : Nat} (hs : entryStart? f payable = some bC) {e : HBlock}
    (he : f.blocks.head? = some e) {env : HEnv} {st : H.State} {o : FOut} (h : ExecBlocks S I f env none e.id st o) :
    (payable = false ∧ I.weiValue.toNat ≠ 0 ∧ o = .halt (.ends (.error (.revert .empty)))) ∨
      ((payable = false → I.weiValue.toNat = 0) ∧ ∃ env' prev, ExecBlocks S I f env' prev bC st o) := by
  unfold entryStart? at hs
  cases hp : prologue? f with
  | none => rw [hp] at hs; cases hs
  | some b =>
    rw [hp, Option.bind_some] at hs
    have h1 := prologue_run hp he h
    cases payable with
    | true =>
      simp only [ite_true, Option.some.injEq] at hs
      subst hs
      exact .inr ⟨(fun h => by cases h), _, _, h1⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hs
      rcases guard_run hs h1 with ⟨hn, ho⟩ | ⟨hn, env', h2⟩
      · exact .inl ⟨rfl, hn, ho⟩
      · exact .inr ⟨fun _ => hn, _, _, h2⟩

end H

/-! ## Soundness -/

section Sound

open Fe.Sonatina Fe.Sonatina.H

variable {S : HSection} {I : ExecutionEnv}

theorem effectArgOk_some {P : Program} {effects : Array EntryEffect} {p : ParamRec} {o : Fe.Sonatina.Operand}
    (h : effectArgOk P effects p o = true) :
    ∃ q sp a e, p = ⟨.effect q, .stateRef sp⟩ ∧ o = .imm 256 a ∧ effects.find? (·.provider == q) = some e ∧
      effectSlot? P e = some (sp, a) := by
  obtain ⟨inp, cls⟩ := p
  cases inp with
  | param => cases cls <;> cases o <;> simp [effectArgOk] at h
  | effect q =>
    cases cls with
    | stateRef sp =>
      cases o with
      | var => simp [effectArgOk] at h
      | imm bits a =>
        simp only [effectArgOk, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        cases hf : effects.find? (·.provider == q) with
        | none => simp [hf] at h
        | some e =>
          rw [hf, Option.bind_some] at h
          cases hs : effectSlot? P e with
          | none => rw [hs] at h; cases h
          | some pr =>
            obtain ⟨sp', a'⟩ := pr
            rw [hs] at h
            simp only [decide_eq_true_eq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨q, sp', a', e, rfl, rfl, hf, hs⟩
    | _ => cases o <;> simp [effectArgOk] at h

/-- U arguments `effectArgsOk` accepts carry the spec's effect arguments to the callee's parameters (`InputRel`). -/
theorem effectArgsOk_rel {P : Program} {effects : Array EntryEffect} {W : W} {s : InterpState} {env : HEnv} :
    ∀ {ps : List ParamRec} {os : List Fe.Sonatina.Operand} {vs : List H.Val},
    effectArgsOk P effects ps os = true → os.mapM (evalOp env) = some vs →
    vs.length = ps.length ∧ ∀ (j : Nat) p x, ps[j]? = some p → vs[j]? = some x →
      InputRel W s #[] (effectArgs P effects) p x
  | [], [], vs, _, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    simp
  | p :: ps, o :: os, vs, h, hm => by
    simp only [effectArgsOk, Bool.and_eq_true] at h
    obtain ⟨q, sp, a, e, rfl, rfl, hf, hs⟩ := effectArgOk_some h.1
    cases hos : os.mapM (evalOp env) with
    | none => simp [List.mapM_cons, evalOp, hos] at hm
    | some vs' =>
      simp [List.mapM_cons, evalOp, hos] at hm
      subst hm
      obtain ⟨hl, hr⟩ := effectArgsOk_rel h.2 hos
      refine ⟨by simp [hl], ?_⟩
      intro j p x hp hx
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hx
        subst hp hx
        refine ⟨.host sp a none, ?_, ?_⟩
        · simp [effectArgs, Array.find?_map, Function.comp_def, hf, effectRef, hs]
        · simp [ValRel]
      | succ j => exact hr j p x (by simpa using hp) (by simpa using hx)
  | [], _ :: _, _, h, _ => by simp [effectArgsOk] at h
  | _ :: _, [], _, h, _ => by simp [effectArgsOk] at h

/-- The call of a body `emptyBody` accepts, with no argument, from interpreter state `s`: it returns unit, the cells
    and the world as they were.  What makes the compiler's omission of the call harmless (POC-PLAN §0.1 item 3). -/
theorem callFunc_emptyBody {P : Program} {f : FuncId} (he : emptyBody P f = true) (host : Fe.Host.Host Fe.EVM.Env World)
    (effects : Array (Nat × Ref)) (s : InterpState) (w : World) :
    (((callFunc P host f #[] effects).run s).run).exec I w = some (.ok (.ok (unitValue, s), w)) := by
  unfold emptyBody at he
  cases hb : (P.funcs[f]?).bind Func.body? with
  | none => rw [hb] at he; cases he
  | some b =>
    rw [hb] at he
    obtain ⟨func, hfunc, hbody⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨owner, proj, dimpl, res, hk⟩ := body?_some hbody
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at he
    obtain ⟨⟨⟨⟨hpc, hin⟩, hro⟩, hdr⟩, hblk⟩ := he
    cases hbe : b.blocks[b.entry]? with
    | none => rw [hbe] at hblk; cases hblk
    | some blk =>
      rw [hbe] at hblk
      simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk
      obtain ⟨hst, ht⟩ := hblk
      let r0 : FnRec :=
        { symbol := "", origin := .body f [] false, params := [], ret := .erased, prologue := [], blocks := [],
          helpers := [], values := [], roots := [], stmts := [], phis := [], paramStores := [], edges := [],
          sides := [], terms := [] }
      have hE : EntryFacts P b r0 [] := by
        refine ⟨by simp [r0, FnRec.arity, hpc], rfl, List.nodup_nil, noFlags_of hdr, ?_, ?_, by simp [hin], ?_⟩
        · intro k info hk'; simp [hro] at hk'
        · intro input hm; simp [hin] at hm
        · intro k p hk'; simp [r0] at hk'
      have hA : (#[] : Array Value).size = r0.arity ∧ ([] : List Fe.Sonatina.H.Val).length = r0.params.length ∧
          ∀ (j : Nat) p x, r0.params[j]? = some p → ([] : List Fe.Sonatina.H.Val)[j]? = some x →
            InputRelB ({} : W) s #[] effects p x :=
        ⟨by simp [r0, FnRec.arity], rfl, by intro j p x hp; simp [r0] at hp⟩
      have hent := enter_run (host := host) (s := s) hfunc hk hE hA
      rw [hin, hro] at hent
      apply callFunc_returnsTo
      refine ⟨frame0 f b effects s.cells.size, s, w, frame0 f b effects s.cells.size, ?_, .refl _ _ _, ?_⟩
      · unfold EnterOk
        rw [hent]
        rfl
      · refine ⟨rfl, rfl, rfl, fun s' => by
          rw [applyFlags_eq (fr := frame0 f b effects s.cells.size) (noFlags_of hdr)]; rfl,
          blk, none, hbe, ?_, ?_, rfl⟩
        · simp [frame0, hst]
        · revert ht
          cases blk.terminator <;> simp
          rename_i v
          cases v <;> simp

theorem exec_payGuard (payable : Bool) (regionLen : Nat) (creations : List (String × ByteArray)) (s : InterpState)
    (w : World) :
    (((payGuard payable (specHost regionLen creations)).run s).run).exec I w =
      if payable = false ∧ I.weiValue.toNat ≠ 0 then some (.error (.revert .empty))
      else some (.ok (.ok ((), s), w)) := by
  unfold payGuard
  cases payable with
  | true => rfl
  | false =>
    simp only [Bool.not_false, ite_true, Sem.nonPayable, go_bind, go_liftHost, specHost_callValue, Fe.EVM.callvalue,
      Fe.M.exec_bind, Fe.M.exec_read, bind_assoc, pure_bind]
    by_cases hn : I.weiValue.toNat = 0 <;> simp [hn]

/-- B2: every run of the init ABI function, from a state related to the spec's, is matched by `initBody`: a return by
    `initBody` going on with the world related, a halt by an exit of `initBody` it matches (never `ub`, never
    `exhausted`). -/
theorem initAbi_sim {P : Program} {fns : List FnRec} {abi : String} {user : Bool}
    (hok : initAbi? P S.module fns abi = some user) {st : H.State} {o : FOut} (h : ExecFunc S I abi [] st o)
    {s : InterpState} {w : World} (hrel : StRel {} s w st) (regionLen : Nat) (creations : List (String × ByteArray)) :
    (∀ vals st', o = .ret vals st' → ∃ s' w', (((initBody P (specHost regionLen creations)).run s).run).exec I w =
        some (.ok (.ok ((), s'), w')) ∧ WorldRel w' st') ∧
      (∀ out, o = .halt out → ∃ e, (((initBody P (specHost regionLen creations)).run s).run).exec I w =
        some (.error e) ∧ OutMatches out e) := by
  unfold initAbi? at hok
  obtain ⟨f, hf, hok⟩ := Option.bind_eq_some_iff.mp hok
  obtain ⟨bC, hs, hok⟩ := Option.bind_eq_some_iff.mp hok
  obtain ⟨e, env, he, hr⟩ := func_mk hf h
  have hg := exec_payGuard (I := I) P.contract.init.payable regionLen creations s w
  unfold initBody
  rcases entryStart_run hs he hr with ⟨hpay, hn, ho⟩ | ⟨hpay, env', prev, hr'⟩
  · subst ho
    have hx : (((payGuard P.contract.init.payable (specHost regionLen creations)).run s).run).exec I w =
        some (.error (.revert .empty)) := by rw [hg]; simp [hpay, hn]
    refine ⟨fun vals st' h => (by cases h), fun out hout => ?_⟩
    cases hout
    exact ⟨_, exec_bind_exit hx, ⟨_, rfl, .revert _⟩⟩
  · have hgok : (((payGuard P.contract.init.payable (specHost regionLen creations)).run s).run).exec I w =
        some (.ok (.ok ((), s), w)) := by
      simp only [hg, show ¬(P.contract.init.payable = false ∧ I.weiValue.toNat ≠ 0) from fun ⟨h1, h2⟩ => h2 (hpay h1),
        ite_false]
    rw [exec_bind_ok hgok]
    split at hok
    · rename_i id hbC
      split at hok
      · rename_i hemp
        rcases blocks_empty hbC rfl rfl hr' with ⟨d, ht, _⟩ | ⟨vals, ht, ho⟩ | ⟨_, ht, _⟩ <;>
          simp only [stepTerm, List.mapM_nil, Option.pure_def] at ht <;> cases ht
        subst ho
        refine ⟨fun vals' st' h => ?_, fun out h => (by cases h)⟩
        cases h
        exact ⟨s, w, by rw [exec_bind_ok (callFunc_emptyBody hemp _ _ s w)]; rfl, hrel.world⟩
      · cases hok
    · rename_i id g os hbC
      split at hok
      · rename_i hcall
        unfold entryCallOk at hcall
        cases hrec : recOf fns g with
        | none => rw [hrec] at hcall; cases hcall
        | some r =>
          rw [hrec] at hcall
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcall
          obtain ⟨⟨⟨⟨hfid, har⟩, hargs⟩, hbud⟩, hchk⟩ := hcall
          have hsym := recOf_symbol hrec
          have hsim := checkFn_soundB hchk (mem_closureP P _ fns r) S rfl _ hfid regionLen creations I
          have hbd : budgetOf (computeBudgets P S.module (closureP P S.module fns r)) r.symbol > 0 →
              ({} : W).req0 + ({} : W).spent + budgetOf (computeBudgets P S.module (closureP P S.module fns r)) r.symbol <
                Fe.Sonatina.H.heapBudget := fun _ => by simpa using hbud
          have hargsRel : ∀ {vs : List H.Val}, os.mapM (evalOp env') = some vs →
              ArgsRel ({} : W) s r #[] (effectArgs P P.contract.init.effects) vs := by
            intro vs hvs
            obtain ⟨hl, hin⟩ := effectArgsOk_rel (W := {}) (s := s) hargs hvs
            exact ⟨by simp [har], hl, hin, effectArgs_ok P _⟩
          rcases blocks_noPhis hbC rfl hr' with ⟨env₂, st₂, d, hbody, ht, _⟩ | ⟨env₂, st₂, vals, hbody, ht, ho⟩ |
              ⟨env₂, st₂, out, hbody, ht, _⟩ | ⟨out, hbody, ho⟩
          · simp [stepTerm] at ht
          · rcases body_call hbody with ⟨vs, vals', st', env'', hvs, hc, hb, hr''⟩ | ⟨vs, out, hvs, hc, ho'⟩
            · obtain ⟨rfl, rfl⟩ := bindVals_nil_iff hb
              cases hr''
              simp only [stepTerm, List.mapM_nil, Option.pure_def, TRes.ret.injEq] at ht
              subst ht ho
              rw [← hsym] at hc
              obtain ⟨W', v, s', w', -, -, -, hret, -, hrel'⟩ :=
                (hsim _ _ _ hc {} s w #[] _ [] hbd (hargsRel hvs).toB (fun _ _ _ _ h => by simp at h) hrel).1 _ _ rfl
              refine ⟨fun vals'' st'' h => ?_, fun out h => (by cases h)⟩
              cases h
              exact ⟨s', w', by rw [exec_bind_ok (callFunc_returnsTo hret)]; rfl, hrel'.world⟩
            · cases ho'
          · simp [stepTerm] at ht
          · subst ho
            rcases body_call hbody with ⟨vs, vals', st', env'', hvs, hc, hb, hr''⟩ | ⟨vs, out', hvs, hc, ho'⟩
            · obtain ⟨rfl, rfl⟩ := bindVals_nil_iff hb
              cases hr''
            · cases ho'
              rw [← hsym] at hc
              obtain ⟨e', hex, hm⟩ := (hsim _ _ _ hc {} s w #[] _ [] hbd (hargsRel hvs).toB (fun _ _ _ _ h => by simp at h) hrel).2 _ rfl quietB_nil
              refine ⟨fun vals st' h => (by cases h), fun out h => ?_⟩
              cases h
              exact ⟨e', exec_bind_exit (callFunc_exitsWith hex), hm⟩
      · cases hok
    · cases hok

theorem initRoot?_some {f : HFunc} {abi e : String} (h : initRoot? f = some (abi, e)) :
    ∃ b id x y tx ty, prologue? f = some b ∧ f.block? b = some ⟨id, [], [⟨[], .base (.call abi [])⟩,
      ⟨[(x, tx)], .base (.symAddr e)⟩, ⟨[(y, ty)], .base (.symSize e)⟩], .returnCode (.var x) (.var y)⟩ ∧ x ≠ y := by
  unfold initRoot? at h
  obtain ⟨b, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i id abi' x tx e' y ty e'' x' y' hb
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, hxy⟩ := hc
      cases h
      exact ⟨b, _, _, _, _, _, hp, hb, hxy⟩
    · cases h
  · cases h

/-- B1 with B2: every run of the init section's root function, from a state related to the spec's, halts as `initBody`
    ends: with a stop with the code of the runtime embed when `initBody` goes on, the worlds related; with an exit
    related to `initBody`'s otherwise.  Never `ub`, never `exhausted`. -/
theorem initSection_sim {P : Program} {M : HModule} {entry : String} {fns : List FnRec}
    (hok : initOk P M entry fns = true) {e : String} (he : initEmbed? M entry = some e)
    {si : List (String × Nat × Nat)} {off size : Nat} (hsym : si.lookup e = some (off, size))
    {st : H.State} {out : H.Outcome} (h : ExecFunc ⟨M, entry, si⟩ I entry [] st (.halt out))
    {s : InterpState} {w : World} (hrel : StRel {} s w st) (regionLen : Nat) (creations : List (String × ByteArray)) :
    (∃ s' w' hw, out = .ends (.error (.stop (I.code.readWithPadding off size) hw)) ∧ WorldEq w' hw ∧
        (((initBody P (specHost regionLen creations)).run s).run).exec I w = some (.ok (.ok ((), s'), w'))) ∨
      (∃ e', (((initBody P (specHost regionLen creations)).run s).run).exec I w = some (.error e') ∧
        OutMatches out e') := by
  simp only [initOk, Bool.and_eq_true] at hok
  obtain ⟨-, hok⟩ := hok
  cases hf : M.func? entry with
  | none => simp [initEmbed?, hf] at he
  | some f =>
    simp only [hf, Option.bind_some] at hok
    simp only [initEmbed?, hf, Option.bind_some, Option.map_eq_some_iff] at he
    obtain ⟨⟨abi, e'⟩, hroot, he'⟩ := he
    simp only at he'
    subst e'
    rw [hroot] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨-, hok⟩ := hok
    cases habi : initAbi? P M fns abi with
    | none => rw [habi] at hok; cases hok
    | some user =>
    obtain ⟨b, id, x, y, tx, ty, hp, hb, hxy⟩ := initRoot?_some hroot
    obtain ⟨e₀, env, he₀, hr⟩ := func_mk hf h
    have hr1 := prologue_run hp he₀ hr
    have hsA : ∀ (env : HEnv) (st : H.State),
        stepInst (HSection.ctx ⟨M, entry, si⟩) I env st (.base (.symAddr e)) = .ok [.int 256 off] st := by
      intro env st; simp [stepInst, HSection.ctx, hsym]
    have hsS : ∀ (env : HEnv) (st : H.State),
        stepInst (HSection.ctx ⟨M, entry, si⟩) I env st (.base (.symSize e)) = .ok [.int 256 size] st := by
      intro env st; simp [stepInst, HSection.ctx, hsym]
    -- the instructions after the call: the embed's place and size, nothing else
    have htail : ∀ {env : HEnv} {st : H.State} {o : BOut},
        ExecBody ⟨M, entry, si⟩ I env [⟨[(x, tx)], .base (.symAddr e)⟩, ⟨[(y, ty)], .base (.symSize e)⟩] st o →
        ∃ env', env'[x]? = some (.int 256 off) ∧ env'[y]? = some (.int 256 size) ∧ o = .cont env' st := by
      intro env st o h
      rcases body_cons rfl h with ⟨vals, st', env', hi, hb, hr⟩ | ⟨e, hi, -⟩ | ⟨hi, -⟩ <;>
        rw [hsA] at hi <;> cases hi
      obtain rfl := bindVals_one hb
      rcases body_cons rfl hr with ⟨vals, st', env', hi, hb, hr⟩ | ⟨e, hi, -⟩ | ⟨hi, -⟩ <;>
        rw [hsS] at hi <;> cases hi
      obtain rfl := bindVals_one hb
      cases hr
      exact ⟨_, by rw [insert_ne hxy.symm, Std.TreeMap.getElem?_insert_self], Std.TreeMap.getElem?_insert_self, rfl⟩
    rcases blocks_noPhis hb rfl hr1 with ⟨env₂, st₂, d, hbody, ht, _⟩ | ⟨env₂, st₂, vals, hbody, ht, _⟩ |
        ⟨env₂, st₂, out', hbody, ht, ho⟩ | ⟨out', hbody, ho⟩
    · rcases body_call hbody with ⟨vs, vals, st', env', hvs, hc, hbv, hr'⟩ | ⟨vs, out'', hvs, hc, ho'⟩
      · obtain ⟨env'', h1, h2, ho'⟩ := htail hr'
        cases ho'
        simp [stepTerm, evalOp, h1, h2, H.Val.isScalar] at ht
      · cases ho'
    · rcases body_call hbody with ⟨vs, vals, st', env', hvs, hc, hbv, hr'⟩ | ⟨vs, out'', hvs, hc, ho'⟩
      · obtain ⟨env'', h1, h2, ho'⟩ := htail hr'
        cases ho'
        simp [stepTerm, evalOp, h1, h2, H.Val.isScalar] at ht
      · cases ho'
    · cases ho
      rcases body_call hbody with ⟨vs, vals, st', env', hvs, hc, hbv, hr'⟩ | ⟨vs, out'', hvs, hc, ho'⟩
      · obtain ⟨env'', h1, h2, ho'⟩ := htail hr'
        cases ho'
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs
        subst hvs
        obtain ⟨s', w', hx, hw⟩ := (initAbi_sim habi hc hrel regionLen creations).1 _ _ rfl
        simp only [stepTerm, evalOp, h1, h2, H.Val.isScalar, Bool.and_self, ite_true, H.State.word, H.Val.word,
          TRes.halt.injEq] at ht
        exact .inl ⟨s', w', _, ht.symm, hw, hx⟩
      · cases ho'
    · cases ho
      rcases body_call hbody with ⟨vs, vals, st', env', hvs, hc, hbv, hr'⟩ | ⟨vs, out'', hvs, hc, ho'⟩
      · obtain ⟨env'', h1, h2, ho'⟩ := htail hr'
        cases ho'
      · cases ho'
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs
        subst hvs
        obtain ⟨e', hx, hm⟩ := (initAbi_sim habi hc hrel regionLen creations).2 _ rfl
        exact .inr ⟨e', hx, hm⟩

/-- An H exit related to the spec's ends as it does, the model's run first (`EndsAs`). -/
theorem ExitRel.endsAs {x e : Exit World} (h : ExitRel x e) : EndsAs (some (.error e)) (some (.error x)) := by
  cases h with
  | revert data => exact .exit _
  | panic code => exact .panic_revert code
  | static => exact .exit _
  | trap => exact .exit _
  | oob => exact .exit _
  | stop hw => exact .stop_stop hw.1 hw.2.1 hw.2.2.2.2

/-- The model's deployment, its result put after `runtime`, when `initBody` goes on from no cells and reserved memory:
    `runtime`, in the world `initBody` leaves. -/
theorem init_exec_ok {P : Program} (hp : initPlanOk P = true) {initLen runtimeLen : Nat}
    {creations : List (String × ByteArray)} {args runtime : ByteArray} {w w' : World} {s' : InterpState}
    (hb : (((initBody P (specHost initLen creations)).run {}).run).exec I w.reserved = some (.ok (.ok ((), s'), w'))) :
    ((feModel P initLen runtimeLen creations).init args >>= fun tail => pure (runtime ++ tail)).exec I w =
      some (.ok (runtime, w')) := by
  simp only [feModel, bind_assoc, Fe.M.exec_bind, exec_reserve, initEntry_eq hp, exec_bind_ok hb]
  simp

/-- The model's deployment when `initBody` ends with an exit from no cells and reserved memory: that exit. -/
theorem init_exec_exit {P : Program} (hp : initPlanOk P = true) {initLen runtimeLen : Nat}
    {creations : List (String × ByteArray)} {args runtime : ByteArray} {w : World} {e : Exit World}
    (hb : (((initBody P (specHost initLen creations)).run {}).run).exec I w.reserved = some (.error e)) :
    ((feModel P initLen runtimeLen creations).init args >>= fun tail => pure (runtime ++ tail)).exec I w =
      some (.error e) := by
  simp only [feModel, bind_assoc, Fe.M.exec_bind, exec_reserve, initEntry_eq hp, exec_bind_exit hb]

/-- **B1 and B2 against `HRefinesDeployFe`**: the init section `initOk` accepts, under an init symbol table that places
    the runtime embed `e` at `(off, size)`, deploying from code whose bytes there are `runtime`, refines the model's
    deployment of `P`, for any region lengths, creations, arguments and calls. -/
theorem initOk_deploy {P : Program} {M : HModule} {entry er : String} {fns : List FnRec}
    (hok : initOk P M entry fns = true) {e : String} (he : initEmbed? M entry = some e)
    {si sr : List (String × Nat × Nat)} {off size : Nat} (hsym : si.lookup e = some (off, size))
    {creation runtime : ByteArray} (hread : ∀ args, (creation ++ args).readWithPadding off size = runtime)
    (initLen runtimeLen : Nat) (creations : List (String × ByteArray)) (validArgs : ByteArray → Prop)
    (admits : ExecutionEnv → Prop) :
    HRefinesDeployFe (Object.ofModule M entry er si sr) (feModel P initLen runtimeLen creations) creation runtime
      validArgs admits := by
  have hp : initPlanOk P = true := by
    simp only [initOk, Bool.and_eq_true] at hok
    exact hok.1
  intro I σ A feed args out _ hc _ _ _ hd
  have hrel : StRel ({} : W) {} (World.init σ A feed).reserved (H.State.init (World.init σ A feed)) :=
    StRel.init σ A feed
  rcases initSection_sim (I := I) hok he hsym hd hrel initLen creations with ⟨s', w', hw, rfl, hweq, hx⟩ |
      ⟨e', hx, x, rfl, hxe⟩
  · refine ⟨_, rfl, ?_⟩
    rw [init_exec_ok hp hx, hc, hread]
    exact .ok_stop hweq.1 hweq.2.1 hweq.2.2.2.2
  · exact ⟨_, rfl, by rw [init_exec_exit hp hx]; exact hxe.endsAs⟩

end Sound

end Fe.Link2
