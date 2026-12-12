import Fe.Sonatina.Link2.EntryInit
import Fe.Sonatina.Run

/-!
# The runtime's entry templates B4 and B5 (`s4/link2/POC-PLAN.md` §3.4 B, tip T3)

The compiler synthesizes the runtime section's root function (`build_dispatch_root`) and one ABI function per recv arm
(`build_contract_recv_abi`, `crates/mir/src/runtime/synthetic.rs`); fe-spec defines what they mean, `runtime` and
`armEntry` (`Fe/Sem/Contract.lean`).  Temporary templates (decision D-C).

- B4, the root function (`runtimeRoot?`): after the prologue, `x = evm_calldata_size; y = lt x 4; br y bD bS`, block
  `bS` `a = evm_calldata_load 0; b = shr 224 a; c = trunc b i32; br_table c bD cases`.  The default block `bD` reverts
  with no data when the program has no fallback arm and calls the fallback arm's ABI function otherwise
  (`defaultOk`); each case's key is the selector of the first non-fallback arm that has it, and its block calls that
  arm's ABI function (`casesOk`), every non-fallback arm's selector a case's.  A block that calls an ABI function is
  `call w; unreachable`.
- B5, an ABI function (`recvOk`), for an arm that decodes nothing and returns nothing, whose effects are contract fields
  `effectSlot?` places, of a program whose root provider holds no data: after `entryStart?`, the call of the arm's body
  (`entryCallOk`), then `evm_return 0 0`.  An arm that decodes (every arm but a fallback, today) needs the root object
  `armEntry` passes the decoder, a cell U holds in an object (tip T5), and the decoder's body (tip T4); an arm that
  returns a value needs `return_value` (memory, tips T5 and T6).
- The arms the plan leaves out (`Plan.uncovered`, decision D-B) are not checked: the runtime claim excludes the calls
  that pick them (`Plan.Covers`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection stepInst stepTerm bindVals evalOp ExecBody
  ExecBlocks ExecFunc BOut FOut)

/-! ## The checks -/

/-- The value of a type that holds no data, as `emptyValue` makes it (`emptyValue_eq`), computed: an item, and
    structs, tuples and closures of such types. -/
def emptyVal? (P : Program) : Nat → TypeId → Option Value
  | fuel, ty =>
    match P.types[ty]? with
    | some info =>
      match info.kind with
      | .item => some .item
      | .tuple fields | .closure fields =>
        match fuel with
        | 0 => none
        | fuel + 1 => (fields.toList.mapM (emptyVal? P fuel)).map fun vs => .agg vs.toArray
      | .struct fields =>
        match fuel with
        | 0 => none
        | fuel + 1 => (fields.toList.mapM fun field => emptyVal? P fuel field.ty).map fun vs => .agg vs.toArray
      | _ => none
    | none => none

/-- The program's root provider holds no data: `rootObject` puts its value in a fresh cell. -/
def rootEmpty (P : Program) : Bool :=
  match P.contract.runtime.rootProvider with
  | some ty => (emptyVal? P (P.types.size + 1) ty).isSome
  | none => false

/-- B5: the ABI function `w` of arm `i`, an arm that decodes nothing and returns nothing, every effect a contract field
    `effectSlot?` places, the root provider holding no data: after `entryStart?`, a block with no phi that calls the
    arm's body (`entryCallOk`) and returns no data, `evm_return 0 0`; the plan table records `w` as arm `i`'s. -/
def recvOk (P : Program) (M : HModule) (fns : List FnRec) (i : Nat) (w : String) : Bool :=
  match P.contract.runtime.arms[i]? with
  | some arm =>
    arm.decode.isNone && arm.returnValue.isNone && rootEmpty P &&
      arm.effects.toList.all (fun e => (effectSlot? P e).isSome) &&
      synthOk fns w (.recvAbi i) &&
      match M.func? w with
      | some f =>
        match entryStart? f arm.payable with
        | some bC =>
          match f.block? bC with
          | some ⟨_, [], [⟨[], .base (.call g os)⟩], .base (.evmReturn (.imm 256 0) (.imm 256 0))⟩ =>
            entryCallOk P M fns arm.func arm.effects g os
          | _ => false
        | none => false
      | none => false
  | none => false

/-- A block of the dispatch that runs an arm: `call w; unreachable`, with no phi.  The ABI function `w`. -/
def callArm? (f : HFunc) (b : Nat) : Option String :=
  match f.block? b with
  | some ⟨_, [], [⟨[], .base (.call w [])⟩], .base .unreachable⟩ => some w
  | _ => none

/-- Block `b` of the dispatch runs arm `i`: the plan leaves arm `i` out, or `b` calls arm `i`'s ABI function, which
    B5 accepts. -/
def armBlockOk (P : Program) (M : HModule) (plan : Plan) (f : HFunc) (i b : Nat) : Bool :=
  decide (i ∈ plan.uncovered) || match callArm? f b with
    | some w => recvOk P M plan.fns i w
    | none => false

/-- The dispatch's default block `bD` (`DispatchDefault`): `evm_revert 0 0` when the program has no fallback arm, and
    otherwise a block that runs the first fallback arm. -/
def defaultOk (P : Program) (M : HModule) (plan : Plan) (f : HFunc) (bD : Nat) : Bool :=
  match P.contract.runtime.arms.toList.findIdx? (·.fallback) with
  | none => revertEmpty f bD
  | some i => armBlockOk P M plan f i bD

/-- The dispatch's cases against the program's arms: each case `(k, b)` is a 32-bit immediate `k`, the selector of a
    non-fallback arm, and `b` runs the first such arm; every non-fallback arm has a selector below `2 ^ 32` that is a
    case's key. -/
def casesOk (P : Program) (M : HModule) (plan : Plan) (f : HFunc) (cases : List (Fe.Sonatina.Operand × Nat)) :
    Bool :=
  cases.all (fun c => match c.1 with
    | .imm 32 k =>
      match P.contract.runtime.arms.toList.findIdx? (fun a => !a.fallback && a.selector == some k) with
      | some i => armBlockOk P M plan f i c.2
      | none => false
    | _ => false) &&
  P.contract.runtime.arms.toList.all fun a => a.fallback || match a.selector with
    | some k => decide (k < 2 ^ 32) && cases.any fun c => match c.1 with
      | .imm 32 k' => k' == k
      | _ => false
    | none => false

/-- B4 (`build_dispatch_root`): the runtime section's root function, after the prologue:
    `x = evm_calldata_size; y = lt x 4; br y bD bS`, block `bS` `a = evm_calldata_load 0; b = shr 224 a;
    c = trunc b i32; br_table c bD cases`, both with no phi.  The default block and the cases. -/
def runtimeRoot? (f : HFunc) : Option (Nat × List (Fe.Sonatina.Operand × Nat)) :=
  (prologue? f).bind fun b1 =>
    match f.block? b1 with
    | some ⟨_, [], [⟨[(x, _)], .base (.evm .calldataSize [])⟩, ⟨[(y, _)], .base (.cmp .lt (.var x') (.imm 256 4))⟩],
        .base (.br (.var y') bD bS)⟩ =>
      if x' = x ∧ y' = y then
        match f.block? bS with
        | some ⟨_, [], [⟨[(a, _)], .base (.evm .calldataLoad [.imm 256 0])⟩,
            ⟨[(b, _)], .base (.bin .shr (.imm 256 224) (.var a'))⟩,
            ⟨[(c, _)], .base (.cast .trunc (.var b') (.int 32))⟩],
            .base (.brTable (.var c') (some bD') cases)⟩ =>
          if a' = a ∧ b' = b ∧ c' = c ∧ bD' = bD then some (bD, cases) else none
        | _ => none
      else none
    | _ => none

/-- B4 and B5: the runtime section of `M` from its root function `entry` against `P`'s runtime plan, every arm the
    plan does not leave out checked; the plan table's record of the root function is its. -/
def runtimeOk (P : Program) (M : HModule) (entry : String) (plan : Plan) : Bool :=
  synthOk plan.fns entry .runtimeRoot && match (M.func? entry).bind fun f => (runtimeRoot? f).map (f, ·) with
    | some (f, bD, cases) => defaultOk P M plan f bD && casesOk P M plan f cases
    | none => false

/-! ## fe-spec's arm selection -/

section Spec


/-- The arm of `P`'s runtime plan fe-spec's `runtime` runs on calldata `cd`, by its index: the first non-fallback arm
    whose selector is the calldata's, or else the first fallback arm; `none` when it reverts with no data
    (`runtime_exec_armOf`). -/
def armOf (P : Program) (cd : ByteArray) : Option Nat :=
  let arms := P.contract.runtime.arms
  let otherwise := arms.findIdx? (·.fallback)
  if cd.size < 4 then otherwise
  else (arms.findIdx? fun a => !a.fallback && a.selector == some (bytesNat (cd.readWithPadding 0 32) / 2 ^ 224)) <|>
    otherwise

/-- The call picks no arm the plan leaves out. -/
def Plan.Covers (plan : Plan) (P : Program) (I : ExecutionEnv) : Prop :=
  ∀ i, armOf P I.calldata = some i → i ∉ plan.uncovered

theorem list_find?_eq {α : Type} {p : α → Bool} : ∀ {l : List α}, l.find? p = (l.findIdx? p).bind (l[·]?)
  | [] => rfl
  | a :: l => by
    rw [List.find?_cons, List.findIdx?_cons]
    cases hp : p a
    · simp [list_find?_eq (l := l), Option.bind_map]
    · simp

theorem array_find?_eq {α : Type} {p : α → Bool} (xs : Array α) : xs.find? p = (xs.findIdx? p).bind (xs[·]?) := by
  obtain ⟨l⟩ := xs
  simp [list_find?_eq]

/-- The run of the arm of index `i` of `P`'s runtime plan (`armEntry`), or, for none, the revert with no data. -/
def armRun {ρ σ : Type} (P : Program) (host : Fe.Host.Host ρ σ) : Option Nat → InterpM ρ σ Empty
  | some i => armEntry P host (P.contract.runtime.arms[i]?.getD default)
  | none => liftHost (Fe.M.revert ByteArray.empty)

/-- **fe-spec's runtime entry runs the arm `armOf` picks**: on the EVM host, from any cells and world, on a call whose
    calldata is shorter than `2 ^ 64` bytes, `runtime` runs `armEntry` of the arm of index `i` when
    `armOf P I.calldata = some i`, and reverts with no data when it is `none`.  So `armOf` is the specification's own
    selection, for every program. -/
theorem runtime_exec_armOf (P : Program) (regionLen : Nat) (creations : List (String × ByteArray)) {I : ExecutionEnv}
    (hc : CalldataFits I) (s : InterpState) (w : World) :
    (((runtime P (specHost regionLen creations)).run s).run).exec I w =
      (((armRun P (specHost regionLen creations) (armOf P I.calldata)).run s).run).exec I w := by
  have hsz : (UInt256.ofNat I.calldata.size).toNat = I.calldata.size :=
    UInt256.toNat_ofNat_of_lt (Nat.lt_trans hc (by decide))
  have hfb : ∀ (o : Option ArmPlan), (o = P.contract.runtime.arms.find? (·.fallback)) →
      (((match o with
        | some arm => armEntry P (specHost regionLen creations) arm
        | none => liftHost (Fe.M.revert ByteArray.empty) : InterpM Fe.EVM.Env World Empty).run s).run).exec I w =
      (((armRun P (specHost regionLen creations) (P.contract.runtime.arms.findIdx? (·.fallback))).run s).run).exec
        I w := by
    intro o ho
    rw [array_find?_eq] at ho
    cases hi : P.contract.runtime.arms.findIdx? (·.fallback) with
    | none => rw [hi] at ho; subst ho; rfl
    | some i =>
      rw [hi, Option.bind_some] at ho
      subst ho
      obtain ⟨hlt, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp [armRun, Array.getElem?_eq_getElem hlt]
  unfold runtime armOf
  simp only [go_bind, Fe.M.exec_bind, exec_liftHost, specHost_callDataSize, specHost_callDataRead, Fe.EVM.calldatasize,
    Fe.M.exec_read, Fe.M.exec_pure, hsz]
  by_cases hlt : I.calldata.size < 4
  · simp only [hlt, ite_true]
    exact hfb _ rfl
  · simp only [hlt, ite_false]
    rw [go_bind, Fe.M.exec_bind, exec_liftHost]
    simp only [Fe.M.exec_bind, Fe.M.exec_read, Fe.M.exec_pure]
    rw [array_find?_eq]
    cases hi : Array.findIdx?
        (fun a => !a.fallback && a.selector == some (bytesNat (I.calldata.readWithPadding 0 32) / 2 ^ 224))
        P.contract.runtime.arms with
    | none => exact hfb _ rfl
    | some i =>
      obtain ⟨hlt', -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp [armRun, Array.getElem?_eq_getElem hlt']

end Spec

/-! ## An arm's entry, for an arm B5 covers -/

section Arm

variable {ρ σ : Type}

/-- `armEntry` of an arm that decodes nothing and returns nothing, every effect a contract field `effectSlot?`
    places: the non-payable check unless the arm is payable, the root object, the call of the arm's body on the effect
    arguments, and a stop with no data. -/
theorem armEntry_eq {P : Program} {arm : ArmPlan} (hd : arm.decode = none) (hr : arm.returnValue = none)
    (he : ∀ e ∈ arm.effects, (effectSlot? P e).isSome = true) (host : Fe.Host.Host ρ σ) :
    armEntry P host arm = (do
      payGuard arm.payable host
      let _ ← rootObject P
      let _ ← callFunc P host arm.func #[] (effectArgs P arm.effects)
      liftHost (Fe.M.stop ByteArray.empty)) := by
  unfold armEntry payGuard entryEffects effectArgs
  rw [array_mapM_of (g := fun e => (e.provider, effectRef P e))]
  · simp only [hd, hr, pure_bind]
    split <;> simp
  · intro e he'
    obtain ⟨⟨sp, a⟩, hsl⟩ := Option.isSome_iff_exists.mp (he e he')
    obtain ⟨index, field, hsrc, hf, hs, hl, rfl, rfl⟩ := effectSlot?_some hsl
    simp only [hsrc, fieldRef_eq hf hs hl, effectRef, hsl, pure_bind]

theorem list_mapM_option {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f : α → m β} {g : α → Option β} :
    ∀ {l : List α} {vs : List β}, l.mapM g = some vs → (∀ x ∈ l, ∀ y, g x = some y → f x = pure y) →
      l.mapM f = pure vs
  | [], vs, hg, _ => by simp at hg; subst hg; rfl
  | x :: l, vs, hg, h => by
    cases hx : g x with
    | none => simp [List.mapM_cons, hx] at hg
    | some y =>
      cases hl : l.mapM g with
      | none => simp [List.mapM_cons, hx, hl] at hg
      | some ys =>
        simp only [List.mapM_cons, hx, hl, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
          Option.some.injEq] at hg
        subst hg
        rw [List.mapM_cons, h x List.mem_cons_self y hx,
          list_mapM_option hl (fun z hz => h z (List.mem_cons_of_mem _ hz))]
        simp

theorem array_mapM_option {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {f : α → m β} {g : α → Option β}
    {xs : Array α} {vs : List β} (hg : xs.toList.mapM g = some vs)
    (h : ∀ x ∈ xs.toList, ∀ y, g x = some y → f x = pure y) : xs.mapM f = pure vs.toArray := by
  rw [Array.mapM_eq_mapM_toList, list_mapM_option hg h]
  simp

/-- `emptyValue` gives what `emptyVal?` computes, with no host operation and no cell. -/
theorem emptyValue_eq {P : Program} :
    ∀ (fuel : Nat) (ty : TypeId) (v : Value), emptyVal? P fuel ty = some v →
      (emptyValue P fuel ty : InterpM ρ σ Value) = pure v := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty v h
    unfold emptyVal? at h
    unfold emptyValue
    cases hty : P.types[ty]? with
    | none => simp [hty] at h
    | some info =>
      simp only [hty] at h
      simp only [typeInfo, hty, expectSome_some, pure_bind]
      cases hk : info.kind <;> simp only [hk] at h ⊢ <;> cases h
      rfl
  | succ fuel ih =>
    intro ty v h
    unfold emptyVal? at h
    unfold emptyValue
    cases hty : P.types[ty]? with
    | none => simp [hty] at h
    | some info =>
      simp only [hty] at h
      simp only [typeInfo, hty, expectSome_some, pure_bind]
      cases hk : info.kind <;> simp only [hk] at h ⊢ <;> try cases h
      · rfl
      all_goals
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [array_mapM_option hvs (fun x _ y hy => ih _ y hy)]
        rfl

/-- The root object of a program whose root provider holds no data: a fresh cell, the world unchanged. -/
theorem rootObject_exec {P : Program} (h : rootEmpty P = true) {I : ExecutionEnv} (s : InterpState) (w : World) :
    ∃ v s', (((rootObject P : InterpM Fe.EVM.Env World Value).run s).run).exec I w = some (.ok (.ok (v, s'), w)) := by
  unfold rootEmpty at h
  cases hrp : P.contract.runtime.rootProvider with
  | none => simp [hrp] at h
  | some ty =>
    simp only [hrp] at h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    refine ⟨.ref (.cell s.cells.size []), { s with cells := s.cells.push (some v), tys := s.tys.push ty }, ?_⟩
    simp [rootObject, hrp, emptyValue_eq _ _ _ hv]
    rfl

end Arm

/-! ## H's side -/

section H

open Fe.Sonatina Fe.Sonatina.H

variable {S : HSection} {I : ExecutionEnv}

/-- The key of a dispatch case, an immediate. -/
def immKey : Fe.Sonatina.Operand → Nat
  | .imm _ k => k
  | .var _ => 0

/-- The selector H's dispatch computes: the first calldata word shifted right by 224 bits, truncated to 32 bits. -/
def selH (I : ExecutionEnv) : Nat := wrap 32 ((uInt256OfByteArray (I.calldata.readBytes 0 32)).toNat >>> 224)

theorem step_calldataSize (c : H.Ctx) (env : HEnv) (st : H.State) :
    stepInst c I env st (.base (.evm .calldataSize [])) = .ok [.int 256 (UInt256.ofNat I.calldata.size).toNat] st :=
  rfl

theorem step_lt4 (c : H.Ctx) {env : HEnv} (st : H.State) {x n : Nat} (h : env[x]? = some (.int 256 n)) :
    stepInst c I env st (.base (.cmp .lt (.var x) (.imm 256 4))) = .ok [.int 1 (if n < 4 then 1 else 0)] st := by
  simp only [stepInst, evalOp, h, H.Val.isScalar, H.Val.bits, CmpOp.eval, H.State.word, H.Val.word, beq_self_eq_true,
    ite_true]
  by_cases hn : n < 4 <;> simp [hn]

theorem step_calldataLoad0 (c : H.Ctx) (env : HEnv) (st : H.State) :
    stepInst c I env st (.base (.evm .calldataLoad [.imm 256 0])) =
      .ok [.int 256 (uInt256OfByteArray (I.calldata.readBytes 0 32)).toNat] st :=
  rfl

theorem step_shr224 (c : H.Ctx) {env : HEnv} (st : H.State) {a n : Nat} (h : env[a]? = some (.int 256 n)) :
    stepInst c I env st (.base (.bin .shr (.imm 256 224) (.var a))) = .ok [.int 256 (n >>> 224)] st := by
  simp [stepInst, evalOp, h, H.Val.isScalar, H.binVal, BinOp.generic, H.Val.bits, BinOp.eval]

theorem step_trunc32 (c : H.Ctx) {env : HEnv} (st : H.State) {b n : Nat} (h : env[b]? = some (.int 256 n)) :
    stepInst c I env st (.base (.cast .trunc (.var b) (.int 32))) = .ok [.int 32 (wrap 32 n)] st := by
  simp [stepInst, evalOp, h, H.Val.isScalar, H.castVal, Ty.value, Ty.bits, CastOp.eval, H.State.word, H.Val.word,
    H.widths]

/-- `br_table` on immediate keys: the target of the first case whose key is the scrutinee's, else the default. -/
theorem stepTerm_brTable {env : HEnv} {st : H.State} {c sel bD : Nat} {cases : List (Fe.Sonatina.Operand × Nat)}
    (hc : env[c]? = some (.int 32 sel)) (hk : ∀ x ∈ cases, ∃ k, x.1 = .imm 32 k) :
    stepTerm I env st (.base (.brTable (.var c) (some bD) cases)) =
      .goto (((cases.find? fun x => immKey x.1 == sel).map (·.2)).getD bD) := by
  have hm : ∀ (l : List (Fe.Sonatina.Operand × Nat)), (∀ x ∈ l, ∃ k, x.1 = .imm 32 k) →
      l.mapM (caseEval st.word env) = some (l.map fun x => (immKey x.1, x.2)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro h
      obtain ⟨k, hx⟩ := h x List.mem_cons_self
      obtain ⟨o, b⟩ := x
      simp only at hx
      subst hx
      simp [List.mapM_cons, caseEval, evalOp, scalarWord, H.Val.isScalar, H.State.word, H.Val.word, immKey,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
  simp only [stepTerm, evalOp, hc, hm cases hk, H.Val.isScalar, ite_true, H.State.word, H.Val.word, List.find?_map,
    Option.map_map]
  cases hf : cases.find? (fun x => immKey x.1 == sel) <;> simp [hf, Function.comp_def]

theorem runtimeRoot?_some {f : HFunc} {bD : Nat} {cases : List (Fe.Sonatina.Operand × Nat)}
    (h : runtimeRoot? f = some (bD, cases)) :
    ∃ b1 bS id1 idS x y a b c tx ty ta tb tc, prologue? f = some b1 ∧
      f.block? b1 = some ⟨id1, [], [⟨[(x, tx)], .base (.evm .calldataSize [])⟩,
        ⟨[(y, ty)], .base (.cmp .lt (.var x) (.imm 256 4))⟩], .base (.br (.var y) bD bS)⟩ ∧
      f.block? bS = some ⟨idS, [], [⟨[(a, ta)], .base (.evm .calldataLoad [.imm 256 0])⟩,
        ⟨[(b, tb)], .base (.bin .shr (.imm 256 224) (.var a))⟩, ⟨[(c, tc)], .base (.cast .trunc (.var b) (.int 32))⟩],
        .base (.brTable (.var c) (some bD) cases)⟩ := by
  unfold runtimeRoot? at h
  obtain ⟨b1, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hb1
    split at h
    · rename_i hc1
      obtain ⟨rfl, rfl⟩ := hc1
      split at h
      · rename_i hbS
        split at h
        · rename_i hc2
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hc2
          cases h
          exact ⟨b1, _, _, _, _, _, _, _, _, _, _, _, _, _, hp, hb1, hbS⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The dispatch's first block: the size test runs to its end, and its branch only jumps. -/
theorem sizeTest_body {x y : Nat} {tx ty : Ty} {env : HEnv} {st : H.State} {o : BOut}
    (h : ExecBody S I env [⟨[(x, tx)], .base (.evm .calldataSize [])⟩,
      ⟨[(y, ty)], .base (.cmp .lt (.var x) (.imm 256 4))⟩] st o) :
    ∃ env', env'[y]? = some (.int 1 (if (UInt256.ofNat I.calldata.size).toNat < 4 then 1 else 0)) ∧
      o = .cont env' st := by
  rcases body_cons rfl h with ⟨vals, st', env', hi, hbv, hr⟩ | ⟨e', hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_calldataSize] at hi <;> cases hi
  obtain rfl := bindVals_one hbv
  rcases body_cons rfl hr with ⟨vals, st', env', hi, hbv, hr⟩ | ⟨e', hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_lt4 (h := Std.TreeMap.getElem?_insert_self)] at hi <;> cases hi
  obtain rfl := bindVals_one hbv
  cases hr
  exact ⟨_, Std.TreeMap.getElem?_insert_self, rfl⟩

/-- The dispatch's selector block: the selector, then the table. -/
theorem selector_body {a b c : Nat} {ta tb tc : Ty} {env : HEnv} {st : H.State} {o : BOut}
    (h : ExecBody S I env [⟨[(a, ta)], .base (.evm .calldataLoad [.imm 256 0])⟩,
      ⟨[(b, tb)], .base (.bin .shr (.imm 256 224) (.var a))⟩, ⟨[(c, tc)], .base (.cast .trunc (.var b) (.int 32))⟩]
      st o) :
    ∃ env', env'[c]? = some (.int 32 (selH I)) ∧ o = .cont env' st := by
  rcases body_cons rfl h with ⟨vals, st', env', hi, hbv, hr⟩ | ⟨e', hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_calldataLoad0] at hi <;> cases hi
  obtain rfl := bindVals_one hbv
  rcases body_cons rfl hr with ⟨vals, st', env', hi, hbv, hr⟩ | ⟨e', hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_shr224 (h := Std.TreeMap.getElem?_insert_self)] at hi <;> cases hi
  obtain rfl := bindVals_one hbv
  rcases body_cons rfl hr with ⟨vals, st', env', hi, hbv, hr⟩ | ⟨e', hi, -⟩ | ⟨hi, -⟩ <;>
    rw [step_trunc32 (h := Std.TreeMap.getElem?_insert_self)] at hi <;> cases hi
  obtain rfl := bindVals_one hbv
  cases hr
  exact ⟨_, Std.TreeMap.getElem?_insert_self, rfl⟩

/-- B4's H side: a run of the runtime root function goes on, with the state unchanged, in the default block when the
    calldata is shorter than a selector, and otherwise in the block of the first case whose key is the selector `selH`,
    or the default block when there is none. -/
theorem root_run {f : HFunc} {bD : Nat} {cases : List (Fe.Sonatina.Operand × Nat)}
    (hroot : runtimeRoot? f = some (bD, cases)) (hk : ∀ x ∈ cases, ∃ k, x.1 = .imm 32 k) {e : HBlock}
    (he : f.blocks.head? = some e) {env : HEnv} {st : H.State} {o : FOut} (h : ExecBlocks S I f env none e.id st o) :
    ∃ env' prev, ExecBlocks S I f env' prev
      (if (UInt256.ofNat I.calldata.size).toNat < 4 then bD
        else ((cases.find? fun x => immKey x.1 == selH I).map (·.2)).getD bD) st o := by
  obtain ⟨b1, bS, id1, idS, x, y, a, b, c, tx, ty, ta, tb, tc, hp, hb1, hbS⟩ := runtimeRoot?_some hroot
  have h1 := prologue_run hp he h
  rcases blocks_noPhis hb1 rfl h1 with ⟨env₂, st₂, d, hbody, ht, hr⟩ | ⟨env₂, st₂, _, hbody, ht, _⟩ |
      ⟨env₂, st₂, _, hbody, ht, _⟩ | ⟨out, hbody, ho⟩ <;>
    obtain ⟨env', hy, ho'⟩ := sizeTest_body hbody <;> cases ho'
  · simp only [stepTerm, evalOp, hy, H.Val.isScalar, ite_true, H.State.word, H.Val.word, TRes.goto.injEq] at ht
    subst ht
    by_cases hlt : (UInt256.ofNat I.calldata.size).toNat < 4
    · simp only [hlt, ite_true, bne_iff_ne, ne_eq, one_ne_zero, not_false_eq_true] at hr ⊢
      exact ⟨_, _, hr⟩
    · simp only [hlt, ite_false, bne_self_eq_false, Bool.false_eq_true] at hr ⊢
      rcases blocks_noPhis hbS rfl hr with ⟨env₃, st₃, d', hbody', ht', hr₃⟩ | ⟨env₃, st₃, _, hbody', ht', _⟩ |
          ⟨env₃, st₃, _, hbody', ht', _⟩ | ⟨out, hbody', ho'⟩ <;>
        obtain ⟨env'', hc, ho''⟩ := selector_body hbody' <;> cases ho'' <;>
        rw [stepTerm_brTable hc hk] at ht' <;> cases ht'
      exact ⟨_, _, hr₃⟩
  · simp [stepTerm, evalOp, hy, H.Val.isScalar] at ht
  · simp [stepTerm, evalOp, hy, H.Val.isScalar] at ht

end H

/-! ## Soundness -/

section Sound

open Fe.Sonatina Fe.Sonatina.H

variable {S : HSection} {I : ExecutionEnv}

/-- H's selector is fe-spec's. -/
theorem selH_eq (I : ExecutionEnv) : selH I = bytesNat (I.calldata.readWithPadding 0 32) / 2 ^ 224 := by
  rw [selector_eq, selWord_toNat, selH]
  have hu := (uInt256OfByteArray (I.calldata.readBytes 0 32)).val.isLt
  have hlt : (uInt256OfByteArray (I.calldata.readBytes 0 32)).toNat >>> 224 < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity)]
    exact hu
  simp only [wrap]
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt), Int.toNat_natCast]

theorem stepTerm_return00 (env : HEnv) (st : H.State) :
    stepTerm I env st (.base (.evmReturn (.imm 256 0) (.imm 256 0))) = .halt (.ends (.error (.stop .empty st.world))) :=
  rfl

/-- B5: every run of an arm's ABI function B5 accepts, from a state related to the spec's, halts (it never returns), and
    as the arm's entry ends: with an exit related to `armEntry`'s.  Never `ub`, never `exhausted`. -/
theorem recv_sim {P : Program} {fns : List FnRec} {i : Nat} {w : String} (hok : recvOk P S.module fns i w = true)
    {arm : ArmPlan} (harm : P.contract.runtime.arms[i]? = some arm) {st : H.State} {o : FOut}
    (h : ExecFunc S I w [] st o) {s : InterpState} {wW : World} (hrel : StRel {} s wW st) (regionLen : Nat)
    (creations : List (String × ByteArray)) :
    ∃ out, o = .halt out ∧ ∃ e, (((armEntry P (specHost regionLen creations) arm).run s).run).exec I wW =
      some (.error e) ∧ OutMatches out e := by
  unfold recvOk at hok
  rw [harm] at hok
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true, Array.mem_toList_iff] at hok
  obtain ⟨⟨⟨⟨⟨hd, hr⟩, hroot⟩, heff⟩, -⟩, hok⟩ := hok
  rw [armEntry_eq hd hr heff]
  cases hf : S.module.func? w with
  | none => simp [hf] at hok
  | some f =>
  simp only [hf] at hok
  cases hs : entryStart? f arm.payable with
  | none => simp [hs] at hok
  | some bC =>
  simp only [hs] at hok
  split at hok
  · rename_i id g os hbC
    obtain ⟨e₀, env, he, hr⟩ := func_mk hf h
    have hg := exec_payGuard (I := I) arm.payable regionLen creations s wW
    rcases entryStart_run hs he hr with ⟨hpay, hn, ho⟩ | ⟨hpay, env', prev, hr'⟩
    · subst ho
      have hx : (((payGuard arm.payable (specHost regionLen creations)).run s).run).exec I wW =
          some (.error (.revert .empty)) := by rw [hg]; simp [hpay, hn]
      exact ⟨_, rfl, _, exec_bind_exit hx, ⟨_, rfl, .revert _⟩⟩
    · have hgok : (((payGuard arm.payable (specHost regionLen creations)).run s).run).exec I wW =
          some (.ok (.ok ((), s), wW)) := by
        simp only [hg, show ¬(arm.payable = false ∧ I.weiValue.toNat ≠ 0) from fun ⟨h1, h2⟩ => h2 (hpay h1),
          ite_false]
      rw [exec_bind_ok hgok]
      obtain ⟨v₀, s₁, hro⟩ := rootObject_exec hroot (I := I) s wW
      rw [exec_bind_ok hro]
      unfold entryCallOk at hok
      cases hrec : recOf fns g with
      | none => rw [hrec] at hok; cases hok
      | some r =>
      rw [hrec] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨⟨hfid, har⟩, hargs⟩, hchk⟩ := hok
      have hsym := recOf_symbol hrec
      have hsim := checkFn_sound hchk (mem_closure _ fns r) S rfl _ hfid regionLen creations I
      have hrel₁ : StRel ({} : W) s₁ wW st := hrel
      have hargsRel : ∀ {vs : List H.Val}, os.mapM (evalOp env') = some vs →
          ArgsRel ({} : W) s₁ r #[] (effectArgs P arm.effects) vs := by
        intro vs hvs
        obtain ⟨hl, hin⟩ := effectArgsOk_rel (W := {}) (s := s₁) hargs hvs
        exact ⟨by simp [har], hl, hin, effectArgs_ok P _⟩
      rcases blocks_noPhis hbC rfl hr' with ⟨env₂, st₂, d, hbody, ht, _⟩ | ⟨env₂, st₂, vals, hbody, ht, _⟩ |
          ⟨env₂, st₂, out, hbody, ht, ho⟩ | ⟨out, hbody, ho⟩
      · rw [stepTerm_return00] at ht; cases ht
      · rw [stepTerm_return00] at ht; cases ht
      · rcases body_call hbody with ⟨vs, vals', st', env'', hvs, hc, hb, hr''⟩ | ⟨vs, out', hvs, hc, ho'⟩
        · obtain ⟨rfl, rfl⟩ := bindVals_nil_iff hb
          cases hr''
          rw [stepTerm_return00] at ht
          cases ht
          rw [← hsym] at hc
          obtain ⟨W', v, s', w', -, -, hret, -, hrel'⟩ :=
            (hsim _ _ _ hc {} s₁ wW #[] _ [] (hargsRel hvs) hrel₁).1 _ _ rfl
          refine ⟨_, ho, _, ?_, ⟨_, rfl, .stop hrel'.1⟩⟩
          rw [exec_bind_ok (callFunc_returnsTo hret), exec_liftHost]
          rfl
        · cases ho'
      · rcases body_call hbody with ⟨vs, vals', st', env'', hvs, hc, hb, hr''⟩ | ⟨vs, out', hvs, hc, ho'⟩
        · obtain ⟨rfl, rfl⟩ := bindVals_nil_iff hb
          cases hr''
        · cases ho'
          rw [← hsym] at hc
          obtain ⟨e', hex, hm⟩ := (hsim _ _ _ hc {} s₁ wW #[] _ [] (hargsRel hvs) hrel₁).2 _ rfl quiet_nil
          exact ⟨_, ho, e', exec_bind_exit (callFunc_exitsWith hex), hm⟩
  · cases hok

/-- The block the dispatch goes on in runs the arm `armOf` picks: it reverts with no data when `armOf` picks none, and
    `armBlockOk` accepts it for the arm `armOf` picks otherwise. -/
theorem dispatch_block {P : Program} {M : HModule} {plan : Plan} {f : HFunc} {bD : Nat}
    {cases : List (Fe.Sonatina.Operand × Nat)} (hd : defaultOk P M plan f bD = true)
    (hcs : casesOk P M plan f cases = true) (hcf : CalldataFits I) :
    (armOf P I.calldata = none ∧ revertEmpty f (if (UInt256.ofNat I.calldata.size).toNat < 4 then bD
        else ((cases.find? fun x => immKey x.1 == selH I).map (·.2)).getD bD) = true) ∨
      ∃ i, armOf P I.calldata = some i ∧ armBlockOk P M plan f i (if (UInt256.ofNat I.calldata.size).toNat < 4 then bD
        else ((cases.find? fun x => immKey x.1 == selH I).map (·.2)).getD bD) = true := by
  have hsz : (UInt256.ofNat I.calldata.size).toNat = I.calldata.size :=
    UInt256.toNat_ofNat_of_lt (Nat.lt_trans hcf (by decide))
  have htl : ∀ (q : ArmPlan → Bool),
      P.contract.runtime.arms.toList.findIdx? q = P.contract.runtime.arms.findIdx? q := by
    intro q
    obtain ⟨l⟩ := P.contract.runtime.arms
    simp
  -- the default block runs the fallback arm, or reverts when there is none
  have hdef : (P.contract.runtime.arms.findIdx? (·.fallback) = none ∧ revertEmpty f bD = true) ∨
      ∃ i, P.contract.runtime.arms.findIdx? (·.fallback) = some i ∧ armBlockOk P M plan f i bD = true := by
    unfold defaultOk at hd
    rw [htl] at hd
    cases hfb : P.contract.runtime.arms.findIdx? (·.fallback) with
    | none => rw [hfb] at hd; exact .inl ⟨rfl, hd⟩
    | some i => rw [hfb] at hd; exact .inr ⟨i, rfl, hd⟩
  simp only [casesOk, Bool.and_eq_true, List.all_eq_true, Array.mem_toList_iff, htl] at hcs
  obtain ⟨hc1, hc2⟩ := hcs
  unfold armOf
  simp only [hsz]
  by_cases hlt : I.calldata.size < 4
  · simp only [hlt, ite_true]
    exact hdef
  · simp only [hlt, ite_false]
    rw [← selH_eq]
    cases hfind : cases.find? (fun x => immKey x.1 == selH I) with
    | some x =>
      obtain ⟨hx, hkx⟩ := List.find?_some hfind |> fun h => (⟨List.mem_of_find?_eq_some hfind, h⟩ : _ ∧ _)
      have h1 := hc1 x hx
      split at h1
      · rename_i k hxk
        simp only [immKey, hxk, beq_iff_eq] at hkx
        subst hkx
        split at h1
        · rename_i i hi
          refine .inr ⟨i, by simp [hi], ?_⟩
          simpa using h1
        · cases h1
      · cases h1
    | none =>
      have hnone : (P.contract.runtime.arms.findIdx? fun a => !a.fallback && a.selector == some (selH I)) = none := by
        rw [Array.findIdx?_eq_none_iff]
        intro a ha
        cases hpa : (!a.fallback && a.selector == some (selH I))
        · rfl
        exfalso
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpa
        obtain ⟨hfa, hsa⟩ := hpa
        have h2 := hc2 a ha
        simp only [hfa, Bool.false_or, hsa, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h2
        obtain ⟨-, y, hy, hky⟩ := h2
        split at hky
        · rename_i k' hyk
          have := List.find?_eq_none.mp hfind y hy
          simp [immKey, hyk] at this
          simp at hky
          exact this hky
        · cases hky
      rw [hnone]
      exact hdef

/-- An H exit related to the spec's, by a spec entry that ends with it: the model's run ends as H's does. -/
theorem specEntry_exit {m : InterpM Fe.EVM.Env World Empty} {w : World} {e : Exit World}
    (h : ((m.run {}).run).exec I w.reserved = some (.error e)) : (specEntry m).exec I w = some (.error e) := by
  simp [specEntry, Fe.M.exec_bind, exec_reserve, h]

/-- **B4 and B5 against `HRefinesFe`**: the runtime section `runtimeOk` accepts refines the model of `P` on the calls
    that pick no arm the plan leaves out, for any symbol tables, region lengths and creations. -/
theorem runtimeOk_sound {P : Program} {M : HModule} {ei er : String} {plan : Plan} (hok : runtimeOk P M er plan = true)
    (si sr : List (String × Nat × Nat)) (initLen runtimeLen : Nat) (creations : List (String × ByteArray)) :
    HRefinesFe (Object.ofModule M ei er si sr) (feModel P initLen runtimeLen creations)
      (fun I => CalldataFits I ∧ plan.Covers P I) := by
  intro I σ A feed out _ ⟨hcf, hcov⟩ hrun
  unfold Object.Runtime at hrun
  simp only [runtimeOk, Bool.and_eq_true] at hok
  obtain ⟨-, hok⟩ := hok
  cases hf : M.func? er with
  | none => simp [hf] at hok
  | some f =>
  cases hroot : runtimeRoot? f with
  | none => simp [hf, hroot] at hok
  | some p =>
  obtain ⟨bD, cases⟩ := p
  simp only [hf, hroot, Option.bind_some, Option.map_some, Bool.and_eq_true] at hok
  obtain ⟨hd, hcs⟩ := hok
  have hk : ∀ x ∈ cases, ∃ k, x.1 = .imm 32 k := by
    intro x hx
    simp only [casesOk, Bool.and_eq_true, List.all_eq_true] at hcs
    have := hcs.1 x hx
    split at this
    · rename_i k hxk; exact ⟨k, hxk⟩
    · cases this
  have hrel : StRel ({} : W) {} (World.init σ A feed).reserved (H.State.init (World.init σ A feed)) :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, Nat.zero_le _⟩
  obtain ⟨e₀, env, he, hr⟩ := func_mk (P := ⟨M, er, sr⟩) hf hrun
  obtain ⟨env', prev, hB⟩ := root_run hroot hk he hr
  have hmodel : ∀ e, (((armRun P (specHost runtimeLen creations) (armOf P I.calldata)).run {}).run).exec I
      (World.init σ A feed).reserved = some (.error e) →
      ((feModel P initLen runtimeLen creations).runtime.exec I (World.init σ A feed)) = some (.error e) := by
    intro e h
    exact specEntry_exit (by rw [runtime_exec_armOf P runtimeLen creations hcf]; exact h)
  rcases dispatch_block hd hcs hcf with ⟨hnone, hrev⟩ | ⟨i, hi, hblk⟩
  · have ho := revertEmpty_run hrev hB
    cases ho
    refine ⟨_, rfl, ?_⟩
    rw [hmodel (.revert .empty) (by rw [hnone]; simp [armRun])]
    exact .exit _
  · have hiu : i ∉ plan.uncovered := hcov i hi
    unfold armBlockOk at hblk
    simp only [hiu, decide_false, Bool.false_or] at hblk
    cases hw : callArm? f _ with
    | none => rw [hw] at hblk; cases hblk
    | some w =>
    rw [hw] at hblk
    cases harm : P.contract.runtime.arms[i]? with
    | none => simp [recvOk, harm] at hblk
    | some arm =>
    unfold callArm? at hw
    split at hw
    · rename_i id w' hbw
      cases hw
      have hnever : ∀ {vs vals st'}, ([] : List Fe.Sonatina.Operand).mapM (evalOp env') = some vs →
          ¬ExecFunc (⟨M, er, sr⟩ : HSection) I w vs (H.State.init (World.init σ A feed)) (.ret vals st') := by
        intro vs vals st' hvs hc
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs
        subst hvs
        obtain ⟨_, h1, -⟩ := recv_sim (S := ⟨M, er, sr⟩) hblk harm hc hrel runtimeLen creations
        cases h1
      rcases blocks_noPhis hbw rfl hB with ⟨env₂, st₂, d, hbody, ht, _⟩ | ⟨env₂, st₂, vals, hbody, ht, _⟩ |
          ⟨env₂, st₂, out', hbody, ht, _⟩ | ⟨out', hbody, ho⟩
      · rcases body_call hbody with ⟨vs, vals', st', env'', hvs, hc, -, -⟩ | ⟨vs, out'', hvs, hc, ho'⟩
        · exact absurd hc (hnever hvs)
        · cases ho'
      · rcases body_call hbody with ⟨vs, vals', st', env'', hvs, hc, -, -⟩ | ⟨vs, out'', hvs, hc, ho'⟩
        · exact absurd hc (hnever hvs)
        · cases ho'
      · rcases body_call hbody with ⟨vs, vals', st', env'', hvs, hc, -, -⟩ | ⟨vs, out'', hvs, hc, ho'⟩
        · exact absurd hc (hnever hvs)
        · cases ho'
      · rcases body_call hbody with ⟨vs, vals', st', env'', hvs, hc, -, -⟩ | ⟨vs, out'', hvs, hc, ho'⟩
        · exact absurd hc (hnever hvs)
        · cases ho'
          cases ho
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs
          subst hvs
          obtain ⟨out₁, hout₁, e, hx, x, rfl, hxe⟩ :=
            recv_sim (S := ⟨M, er, sr⟩) hblk harm hc hrel runtimeLen creations
          cases hout₁
          refine ⟨_, rfl, ?_⟩
          rw [hmodel e (by rw [hi]; simpa [armRun, harm] using hx)]
          exact hxe.endsAs
    · cases hw

end Sound

end Fe.Link2
