import Fe.Sonatina.Stage3.Steps.StoDead
import Fe.Sonatina.Cfg.AdceH

/-!
# Storage loads and stores in H (`load_store`, E2)

What E2's proofs need of H's storage instructions.  `H.stepInst` runs `evm_sload a` (`evm_tload a`) by `H.evmH`, through the
model library's `Fe.EVM.sload` (`tload`): the word `sWord t` of the code owner's (transient) storage at the slot, the state as it
was (`hstep_load`).  `evm_sstore a v` (`evm_tstore a v`) exits `static` under a static call and otherwise writes the account map
`sStore t` (`hstep_store`), which leaves it alone when the code owner has no account (`Fe.EVM.storeWord`).

For `StoDead`'s windows: a memory instruction (`StoDead.memInst`) runs alike in any world (`stepInst_ww`, `hstep_ww`) and keeps
the world and the blocks' addresses (`hstep_mem_ok`); a pure one (`StoDead.pureInst`) never halts (`stepInst_pure`).
-/

namespace Fe.Sonatina.Stage3.Place.StoWorld

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.StoFwd (loadOf storeOf slotNe wordOp)
open Fe.Sonatina.Stage3.Place.StoDead (memEvm)

/-- The EVM operation of a storage load of kind `t` (transient if `true`). -/
def loadOp (t : Bool) : EvmOp := if t then .tload else .sload

/-- The EVM operation of a storage store of kind `t`. -/
def storeOp (t : Bool) : EvmOp := if t then .tstore else .sstore

theorem loadOf_some {i : HInst} {t : Bool} {a : Operand} (h : loadOf i = some (t, a)) :
    i = .base (.evm (loadOp t) [a]) := by
  unfold loadOf at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h

theorem storeOf_some {i : HInst} {t : Bool} {a v : Operand} (h : storeOf i = some (t, a, v)) :
    i = .base (.evm (storeOp t) [a, v]) := by
  unfold storeOf at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h

/-- The word a load of kind `t` reads at slot `k` of the account map `σ`. -/
def sWord (t : Bool) (I : ExecutionEnv) (σ : AccountMap) (k : UInt256) : UInt256 :=
  if t then (σ.get? I.codeOwner).option ⟨0⟩ (fun acc => acc.tstorage.getD k ⟨0⟩) else slotWord I σ k

/-- The account map after a store of kind `t` of `v` at slot `k`. -/
def sStore (t : Bool) (I : ExecutionEnv) (σ : AccountMap) (k v : UInt256) : AccountMap :=
  if t then (σ.get? I.codeOwner).option σ (fun acc => σ.insert I.codeOwner (acc.updateTransientStorage k v))
  else storeWord I.codeOwner σ k v

theorem evmH_load (I : ExecutionEnv) (st : H.State) (t : Bool) (x : H.Val) :
    H.evmH I st (loadOp t) [x] = .ok [.int 256 (sWord t I st.world.accounts (st.uword x)).toNat] st := by
  cases t <;> simp [H.evmH, loadOp, EvmOp.arity, EvmOp.memFree, H.liftFe, EvmOp.run, Fe.EVM.sload, Fe.EVM.tload, sWord,
    Fe.Sonatina.word, H.ofSonatina]

theorem evmH_store (I : ExecutionEnv) (st : H.State) (t : Bool) (x y : H.Val) :
    H.evmH I st (storeOp t) [x, y] = if I.perm then
      .ok [] { st with world := { st.world with accounts := sStore t I st.world.accounts (st.uword x) (st.uword y) } }
    else .exit .static := by
  cases t <;> by_cases hp : I.perm <;>
    simp [H.evmH, storeOp, EvmOp.arity, EvmOp.memFree, H.liftFe, EvmOp.run, Fe.EVM.sstore, Fe.EVM.tstore, sStore, hp]

theorem stepInst_evm (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) (op : EvmOp) (args : List Operand) :
    H.stepInst c I env st (.base (.evm op args)) = match args.mapM (H.evalOp env) with
      | some vs => if vs.all H.Val.isScalar then H.evmH I st op vs else .stuck "an aggregate operand of a scalar instruction"
      | none => .stuck "an operand with no value" := rfl

/-- An EVM instruction runs `H.evmH` on its operands' values, or is stuck. -/
theorem stepInst_evm_cases (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) (op : EvmOp) (args : List Operand) :
    (∃ vs, args.mapM (H.evalOp env) = some vs ∧ vs.all H.Val.isScalar = true ∧
      H.stepInst c I env st (.base (.evm op args)) = H.evmH I st op vs) ∨
    ∃ m, H.stepInst c I env st (.base (.evm op args)) = .stuck m := by
  rw [stepInst_evm]
  cases hm : args.mapM (H.evalOp env) with
  | none => exact .inr ⟨_, rfl⟩
  | some vs =>
    cases hs : vs.all H.Val.isScalar with
    | true => exact .inl ⟨vs, rfl, hs, by simp only [hs, ite_true]⟩
    | false => exact .inr ⟨_, by simp only [hs]; rfl⟩

theorem mapM_one {env : HEnv} {a : Operand} {vs : List H.Val} (h : [a].mapM (H.evalOp env) = some vs) :
    ∃ x, H.evalOp env a = some x ∧ vs = [x] := by
  cases ha : H.evalOp env a with
  | none => simp [ha] at h
  | some x => simp [ha] at h; exact ⟨x, rfl, h.symm⟩

theorem mapM_two {env : HEnv} {a b : Operand} {vs : List H.Val} (h : [a, b].mapM (H.evalOp env) = some vs) :
    ∃ x y, H.evalOp env a = some x ∧ H.evalOp env b = some y ∧ vs = [x, y] := by
  cases ha : H.evalOp env a with
  | none => simp [ha] at h
  | some x =>
    cases hb : H.evalOp env b with
    | none => simp [ha, hb] at h
    | some y => simp [ha, hb] at h; exact ⟨x, y, rfl, rfl, h.symm⟩

/-- What an `HStep` of a statement that `stepInst` runs gives, from what `stepInst` gives. -/
theorem hstep_of_inst {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {s : HStmt}
    {R : SRes H.Val H.State H.Outcome} (h : HStep c I env st s R) (hna : ∀ ty, s.inst ≠ .base (.alloca ty))
    (hno : ∀ ty, s.inst ≠ .objAlloc ty) (hnm : ∀ a, s.inst ≠ .base (.malloc a)) :
    (∃ vs st', R = .ok vs st' ∧ H.stepInst c I env st s.inst = .ok vs st') ∨
    (∃ ex, R = .halt (.ends (.error ex)) ∧ H.stepInst c I env st s.inst = .exit ex) ∨
    (R = .halt .ub ∧ H.stepInst c I env st s.inst = .ub) := by
  cases h with
  | ok h => exact .inl ⟨_, _, rfl, h⟩
  | exit h => exact .inr (.inl ⟨_, rfl, h⟩)
  | ub h => exact .inr (.inr ⟨rfl, h⟩)
  | alloca hs => exact (hna _ hs).elim
  | objAlloc hs => exact (hno _ hs).elim
  | malloc hs => exact (hnm _ hs).elim
  | exhausted hs => exact (hnm _ hs).elim

/-- A storage load steps to the word of its slot, the state as it was. -/
theorem hstep_load {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {s : HStmt} {t : Bool} {a : Operand}
    {R : SRes H.Val H.State H.Outcome} (hi : s.inst = .base (.evm (loadOp t) [a])) (h : HStep c I env st s R) :
    ∃ x, H.evalOp env a = some x ∧ x.isScalar = true ∧
      R = .ok [.int 256 (sWord t I st.world.accounts (st.uword x)).toNat] st := by
  have hr := hstep_of_inst h (fun _ h => by rw [hi] at h; cases h) (fun _ h => by rw [hi] at h; cases h)
    (fun _ h => by rw [hi] at h; cases h)
  rw [hi] at hr
  rcases stepInst_evm_cases c I env st (loadOp t) [a] with ⟨vs, hvs, hsc, he⟩ | ⟨m, he⟩
  · obtain ⟨x, hx, rfl⟩ := mapM_one hvs
    rw [he, evmH_load] at hr
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hsc
    rcases hr with ⟨vs, st', rfl, hok⟩ | ⟨ex, -, hex⟩ | ⟨-, hub⟩
    · cases hok
      exact ⟨x, hx, hsc, rfl⟩
    · cases hex
    · cases hub
  · rw [he] at hr
    rcases hr with ⟨_, _, -, h⟩ | ⟨_, -, h⟩ | ⟨-, h⟩ <;> cases h

/-- A storage store exits `static` under a static call, and otherwise writes its account map. -/
theorem hstep_store {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {s : HStmt} {t : Bool} {a v : Operand}
    {R : SRes H.Val H.State H.Outcome} (hi : s.inst = .base (.evm (storeOp t) [a, v])) (h : HStep c I env st s R) :
    ∃ x y, H.evalOp env a = some x ∧ H.evalOp env v = some y ∧ x.isScalar = true ∧ y.isScalar = true ∧
      R = if I.perm then .ok []
        { st with world := { st.world with accounts := sStore t I st.world.accounts (st.uword x) (st.uword y) } }
      else .halt (.ends (.error .static)) := by
  have hr := hstep_of_inst h (fun _ h => by rw [hi] at h; cases h) (fun _ h => by rw [hi] at h; cases h)
    (fun _ h => by rw [hi] at h; cases h)
  rw [hi] at hr
  rcases stepInst_evm_cases c I env st (storeOp t) [a, v] with ⟨vs, hvs, hsc, he⟩ | ⟨m, he⟩
  · obtain ⟨x, y, hx, hy, rfl⟩ := mapM_two hvs
    rw [he, evmH_store] at hr
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hsc
    refine ⟨x, y, hx, hy, hsc.1, hsc.2, ?_⟩
    by_cases hp : I.perm = true
    · simp only [hp, ite_true] at hr ⊢
      rcases hr with ⟨vs, st', rfl, hok⟩ | ⟨ex, -, hex⟩ | ⟨-, hub⟩
      · cases hok; rfl
      · cases hex
      · cases hub
    · simp only [hp, ite_false, Bool.false_eq_true] at hr ⊢
      rcases hr with ⟨vs, st', -, hok⟩ | ⟨ex, rfl, hex⟩ | ⟨-, hub⟩
      · cases hok
      · cases hex; rfl
      · cases hub
  · rw [he] at hr
    rcases hr with ⟨_, _, -, h⟩ | ⟨_, -, h⟩ | ⟨-, h⟩ <;> cases h

/-! ## Storage words -/

theorem u256_val_eq {a b : UInt256} : a.val = b.val ↔ a = b := by
  constructor
  · intro h; cases a; cases b; simp_all
  · intro h; rw [h]

/-- The storage of kind `t` of an account. -/
def stoOf (t : Bool) (acc : Account) : Storage := if t then acc.tstorage else acc.storage

/-- An account after a store of kind `t`. -/
def upd (t : Bool) (acc : Account) (k v : UInt256) : Account :=
  if t then acc.updateTransientStorage k v
  else if v == default then { acc with storage := acc.storage.erase k } else { acc with storage := acc.storage.insert k v }

theorem sWord_eq (t : Bool) (I : ExecutionEnv) (σ : AccountMap) (k : UInt256) :
    sWord t I σ k = (σ.get? I.codeOwner).option ⟨0⟩ (fun acc => (stoOf t acc).getD k ⟨0⟩) := by
  cases t <;> rfl

theorem sStore_get (t : Bool) (I : ExecutionEnv) (σ : AccountMap) (k v : UInt256) (a : AccountAddress) :
    (sStore t I σ k v).get? a = if a = I.codeOwner then (σ.get? a).map (upd t · k v) else σ.get? a := by
  cases ho : σ.get? I.codeOwner with
  | none =>
    cases t <;> by_cases ha : a = I.codeOwner <;> simp_all [sStore, storeWord, Option.option]
  | some acc =>
    cases t <;> by_cases ha : a = I.codeOwner <;>
      simp_all [sStore, storeWord, Option.option, upd, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert]
    all_goals exact fun h => absurd h.symm ha

theorem stoOf_upd (t t' : Bool) (acc : Account) (k k' v : UInt256) :
    (stoOf t' (upd t acc k v))[k']? =
      if t' = t ∧ k' = k then (if v == default then none else some v) else (stoOf t' acc)[k']? := by
  cases t <;> cases t' <;> by_cases hk : k' = k <;>
    simp [stoOf, upd, Account.updateTransientStorage, hk] <;>
    split <;> simp_all [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase, u256_val_eq] <;>
    exact fun h => absurd h.symm hk

theorem sWord_sStore {t t' : Bool} {I : ExecutionEnv} {σ : AccountMap} {k k' v : UInt256} (h : ¬(t' = t ∧ k' = k)) :
    sWord t' I (sStore t I σ k v) k' = sWord t' I σ k' := by
  rw [sWord_eq, sWord_eq, sStore_get, ite_eq_left rfl]
  cases σ.get? I.codeOwner with
  | none => rfl
  | some acc =>
    simp only [Option.map_some, Option.option, Std.ExtTreeMap.getD_eq_getD_getElem?, stoOf_upd, ite_eq_right h]

theorem upd_nonce (t : Bool) (acc : Account) (k v : UInt256) : (upd t acc k v).nonce = acc.nonce := by
  cases t <;> by_cases hv : (v == default) = true <;> simp [upd, Account.updateTransientStorage, hv]

theorem upd_balance (t : Bool) (acc : Account) (k v : UInt256) : (upd t acc k v).balance = acc.balance := by
  cases t <;> by_cases hv : (v == default) = true <;> simp [upd, Account.updateTransientStorage, hv]

theorem upd_code (t : Bool) (acc : Account) (k v : UInt256) : (upd t acc k v).code = acc.code := by
  cases t <;> by_cases hv : (v == default) = true <;> simp [upd, Account.updateTransientStorage, hv]

/-! ## Account maps equal but in some storage words -/

/-- Two accounts equal but in their words of kind `t` at the slots `k` with `P t k`. -/
structure AccEq (P : Bool → UInt256 → Prop) (as ao : Account) : Prop where
  nonce : as.nonce = ao.nonce
  balance : as.balance = ao.balance
  code : as.code = ao.code
  sto : ∀ t k, ¬ P t k → (stoOf t as)[k]? = (stoOf t ao)[k]?

theorem AccEq.mono {P Q : Bool → UInt256 → Prop} {as ao : Account} (h : AccEq P as ao) (hPQ : ∀ t k, P t k → Q t k) :
    AccEq Q as ao :=
  ⟨h.nonce, h.balance, h.code, fun t k hq => h.sto t k fun hp => hq (hPQ t k hp)⟩

theorem AccEq.upd_both {P : Bool → UInt256 → Prop} {as ao : Account} (h : AccEq P as ao) (t : Bool) (k v : UInt256) :
    AccEq (fun t' k' => P t' k' ∧ ¬(t' = t ∧ k' = k)) (upd t as k v) (upd t ao k v) := by
  refine ⟨by rw [upd_nonce, upd_nonce, h.nonce], by rw [upd_balance, upd_balance, h.balance],
    by rw [upd_code, upd_code, h.code], fun t' k' hn => ?_⟩
  rw [stoOf_upd, stoOf_upd]
  split
  · rfl
  · next hne => exact h.sto t' k' fun hp => hn ⟨hp, hne⟩

theorem AccEq.upd_left {P : Bool → UInt256 → Prop} {as ao : Account} (h : AccEq P as ao) (t : Bool) (k v : UInt256) :
    AccEq (fun t' k' => P t' k' ∨ (t' = t ∧ k' = k)) (upd t as k v) ao := by
  refine ⟨by rw [upd_nonce, h.nonce], by rw [upd_balance, h.balance], by rw [upd_code, h.code], fun t' k' hn => ?_⟩
  rw [stoOf_upd, ite_eq_right fun he => hn (.inr he)]
  exact h.sto t' k' fun hp => hn (.inl hp)

theorem AccEq.eq {as ao : Account} (h : AccEq (fun _ _ => False) as ao) : as = ao := by
  have hs : as.storage = ao.storage := Std.ExtTreeMap.ext_getElem? fun k => h.sto false k id
  have ht : as.tstorage = ao.tstorage := Std.ExtTreeMap.ext_getElem? fun k => h.sto true k id
  obtain ⟨⟨n₁, b₁, s₁, c₁⟩, t₁⟩ := as
  obtain ⟨⟨n₂, b₂, s₂, c₂⟩, t₂⟩ := ao
  have hn := h.nonce
  have hb := h.balance
  have hc := h.code
  simp only at hs ht hn hb hc
  subst hs ht hn hb hc
  rfl

/-- Two account maps equal but in the code owner's words of kind `t` at the slots `k` with `P t k`: the code owner has an
    account in both or in neither. -/
structure AccAg (I : ExecutionEnv) (P : Bool → UInt256 → Prop) (σs σo : AccountMap) : Prop where
  other : ∀ a, a ≠ I.codeOwner → σs.get? a = σo.get? a
  owner : (σs.get? I.codeOwner = none ∧ σo.get? I.codeOwner = none) ∨
    ∃ as ao, σs.get? I.codeOwner = some as ∧ σo.get? I.codeOwner = some ao ∧ AccEq P as ao

theorem AccAg.refl (I : ExecutionEnv) (σ : AccountMap) : AccAg I (fun _ _ => False) σ σ := by
  refine ⟨fun _ _ => rfl, ?_⟩
  cases h : σ.get? I.codeOwner with
  | none => exact .inl ⟨rfl, rfl⟩
  | some acc => exact .inr ⟨acc, acc, rfl, rfl, ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩⟩

theorem AccAg.mono {I : ExecutionEnv} {P Q : Bool → UInt256 → Prop} {σs σo : AccountMap} (h : AccAg I P σs σo)
    (hPQ : ∀ t k, P t k → Q t k) : AccAg I Q σs σo := by
  refine ⟨h.other, ?_⟩
  rcases h.owner with hn | ⟨as, ao, hs, ho, he⟩
  · exact .inl hn
  · exact .inr ⟨as, ao, hs, ho, he.mono hPQ⟩

theorem AccAg.eq {I : ExecutionEnv} {σs σo : AccountMap} (h : AccAg I (fun _ _ => False) σs σo) : σs = σo := by
  refine Std.ExtTreeMap.ext_getElem? fun a => ?_
  rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
  by_cases ha : a = I.codeOwner
  · subst ha
    rcases h.owner with ⟨hs, ho⟩ | ⟨as, ao, hs, ho, he⟩
    · rw [hs, ho]
    · rw [hs, ho, he.eq]
  · exact h.other a ha

/-- A load of a slot where the maps agree reads the same word. -/
theorem AccAg.load {I : ExecutionEnv} {P : Bool → UInt256 → Prop} {σs σo : AccountMap} (h : AccAg I P σs σo) {t : Bool}
    {k : UInt256} (hk : ¬ P t k) : sWord t I σs k = sWord t I σo k := by
  rw [sWord_eq, sWord_eq]
  rcases h.owner with ⟨hs, ho⟩ | ⟨as, ao, hs, ho, he⟩
  · rw [hs, ho]
  · simp only [hs, ho, Option.option, Std.ExtTreeMap.getD_eq_getD_getElem?, he.sto t k hk]

/-- The same store in both: the maps agree at its slot after it. -/
theorem AccAg.store_both {I : ExecutionEnv} {P : Bool → UInt256 → Prop} {σs σo : AccountMap} (h : AccAg I P σs σo)
    (t : Bool) (k v : UInt256) :
    AccAg I (fun t' k' => P t' k' ∧ ¬(t' = t ∧ k' = k)) (sStore t I σs k v) (sStore t I σo k v) := by
  refine ⟨fun a ha => by rw [sStore_get, sStore_get, ite_eq_right ha, ite_eq_right ha]; exact h.other a ha, ?_⟩
  rw [sStore_get, sStore_get, ite_eq_left rfl, ite_eq_left rfl]
  rcases h.owner with ⟨hs, ho⟩ | ⟨as, ao, hs, ho, he⟩
  · exact .inl ⟨by rw [hs]; rfl, by rw [ho]; rfl⟩
  · exact .inr ⟨_, _, by rw [hs]; rfl, by rw [ho]; rfl, he.upd_both t k v⟩

/-- A store in the first only: the maps may differ at its slot after it. -/
theorem AccAg.store_left {I : ExecutionEnv} {P : Bool → UInt256 → Prop} {σs σo : AccountMap} (h : AccAg I P σs σo)
    (t : Bool) (k v : UInt256) : AccAg I (fun t' k' => P t' k' ∨ (t' = t ∧ k' = k)) (sStore t I σs k v) σo := by
  refine ⟨fun a ha => by rw [sStore_get, ite_eq_right ha]; exact h.other a ha, ?_⟩
  rw [sStore_get, ite_eq_left rfl]
  rcases h.owner with ⟨hs, ho⟩ | ⟨as, ao, hs, ho, he⟩
  · exact .inl ⟨by rw [hs]; rfl, ho⟩
  · exact .inr ⟨_, _, by rw [hs]; rfl, ho, he.upd_left t k v⟩

/-! ## Instructions that keep the world -/

/-- The result of an instruction keeps the world `w`. -/
def KeepsWorld (w : World) : H.IRes → Prop
  | .ok _ st => st.world = w
  | _ => True

theorem write_world (st : H.State) (r : H.Range) (cs : List H.MByte) : (st.write r cs).world = st.world := by
  cases r <;> rfl

theorem evmH_keeps {I : ExecutionEnv} {st : H.State} {op : EvmOp} (vs : List H.Val)
    (hm : memEvm op = true ∨ op = .returnDataCopy) : KeepsWorld st.world (H.evmH I st op vs) := by
  have hc : op = .mload ∨ op = .mstore ∨ op = .mstore8 ∨ op = .keccak256 ∨ op = .mcopy ∨ op = .calldataCopy ∨
      op = .codeCopy ∨ op = .returnDataCopy := by
    rcases hm with hm | rfl
    · cases op <;> simp_all [memEvm]
    · simp
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold H.evmH <;>
    simp only [EvmOp.memFree, Bool.false_eq_true, ite_false] <;>
    repeat' first | contradiction | exact trivial | exact rfl | exact write_world .. | split

/-- The result of an instruction keeps the account map `σ`. -/
def KeepsAccounts (σ : AccountMap) : H.IRes → Prop
  | .ok _ st => st.world.accounts = σ
  | _ => True

theorem KeepsWorld.accounts {w : World} {r : H.IRes} (h : KeepsWorld w r) : KeepsAccounts w.accounts r := by
  cases r with
  | ok _ st => exact congrArg World.accounts h
  | _ => trivial

/-- A log entry leaves the account map. -/
theorem emit_accounts {ts : Array UInt256} {bs : ByteArray} {I : ExecutionEnv} {w w' : World} {a : Unit}
    (h : (Fe.EVM.emit ts bs).exec I w = some (.ok (a, w'))) : w'.accounts = w.accounts := by
  simp only [Fe.EVM.emit, Fe.M.exec_bind, Fe.M.exec_read] at h
  split at h
  · simp only [Fe.M.exec_modify, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  · simp at h

/-- A log writes only the world's logs. -/
theorem evmH_log {I : ExecutionEnv} {st : H.State} {n : Nat} (vs : List H.Val) :
    KeepsAccounts st.world.accounts (H.evmH I st (.log n) vs) := by
  unfold H.evmH
  simp only [EvmOp.memFree, Bool.false_eq_true, ite_false]
  repeat' first | contradiction | exact trivial | split
  all_goals
    unfold H.liftFe
    split <;> first | exact trivial | exact emit_accounts ‹_›

/-- An instruction other than an EVM operation keeps the world. -/
theorem stepInst_keeps (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) {i : HInst}
    (hne : ∀ op args, i ≠ .base (.evm op args)) : KeepsWorld st.world (H.stepInst c I env st i) := by
  cases i with
  | base i =>
    cases i with
    | evm op args => exact (hne op args rfl).elim
    | _ =>
      unfold H.stepInst
      dsimp only
      repeat' first | exact trivial | exact rfl | exact write_world .. | split
  | _ =>
    unfold H.stepInst
    dsimp only
    repeat' first | exact trivial | exact rfl | exact write_world .. | split

/-! ## Instructions that read no world -/

/-- An instruction's result with the world `w` put in its state. -/
def wW (w : World) : H.IRes → H.IRes
  | .ok vs st => .ok vs { st with world := w }
  | r => r

section ww

variable (σ : H.State) (w : World)

theorem ww_word : ({ σ with world := w } : H.State).word = σ.word := rfl
theorem ww_uword : ({ σ with world := w } : H.State).uword = σ.uword := rfl
theorem ww_range : ({ σ with world := w } : H.State).range = σ.range := rfl
theorem ww_load : ({ σ with world := w } : H.State).load = σ.load := rfl
theorem ww_loadTy (structs : List (String × List Ty)) (b fuel : Nat) : ∀ o ty,
    H.State.loadTy structs ({ σ with world := w } : H.State) b fuel o ty = H.State.loadTy structs σ b fuel o ty := by
  induction fuel with
  | zero => intro o ty; rw [H.State.loadTy.eq_def, H.State.loadTy.eq_def]; split <;> first | rfl | simp_all
  | succ n ih =>
    intro o ty
    rw [H.State.loadTy.eq_def, H.State.loadTy.eq_def]
    split <;> first | rfl | simp_all

theorem ww_cells : ({ σ with world := w } : H.State).cells = σ.cells := rfl
theorem ww_readBytes : ({ σ with world := w } : H.State).readBytes = σ.readBytes := rfl
theorem ww_binVal : H.binVal ({ σ with world := w } : H.State) = H.binVal σ := rfl
theorem ww_castVal : H.castVal ({ σ with world := w } : H.State) = H.castVal σ := rfl

theorem ww_write (r : H.Range) (cs : List H.MByte) :
    ({ σ with world := w } : H.State).write r cs = { σ.write r cs with world := w } := by
  cases r <;> rfl

theorem ww_writeBytes (r : H.Range) (bs : ByteArray) :
    ({ σ with world := w } : H.State).writeBytes r bs = { σ.writeBytes r bs with world := w } :=
  ww_write σ w r _

end ww

theorem evmH_ww {I : ExecutionEnv} {σ : H.State} {w : World} {op : EvmOp} (hm : memEvm op = true) (vs : List H.Val) :
    H.evmH I { σ with world := w } op vs = wW w (H.evmH I σ op vs) := by
  have hc : op = .mload ∨ op = .mstore ∨ op = .mstore8 ∨ op = .keccak256 ∨ op = .mcopy ∨ op = .calldataCopy ∨
      op = .codeCopy := by
    cases op <;> simp_all [memEvm]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩⟩ <;>
    simp only [H.evmH, EvmOp.memFree, EvmOp.arity, ww_word, ww_uword, ww_range, ww_load, ww_cells, ww_readBytes,
      ww_write, ww_writeBytes, Option.map_some, List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
      ite_false] <;>
    (try simp (config := { decide := true }) [wW]; done)
  all_goals repeat' first | (simp only [wW]; done) | (split <;> try simp_all [wW])

/-- An instruction `StoDead.memInst` accepts runs on a state with another world as on the state, and keeps that world. -/
theorem stepInst_ww {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {σ : H.State} {w : World} {i : HInst}
    (hm : StoDead.memInst i = true) : H.stepInst c I env { σ with world := w } i = wW w (H.stepInst c I env σ i) := by
  cases i with
  | base i =>
    cases i with
    | evm op args =>
      have hm' : memEvm op = true := hm
      rw [stepInst_evm, stepInst_evm]
      cases args.mapM (H.evalOp env) with
      | none => rfl
      | some vs =>
        dsimp only
        by_cases hs : vs.all H.Val.isScalar = true
        · rw [ite_eq_left hs, ite_eq_left hs]
          exact evmH_ww hm' vs
        · rw [ite_eq_right hs, ite_eq_right hs]
          rfl
    | _ =>
      simp only [StoDead.memInst, StoDead.pureInst, Bool.false_eq_true] at hm
      all_goals
        unfold H.stepInst
        simp only [ww_word, ww_range, ww_load, ww_loadTy, ww_binVal, ww_castVal, ww_write, ww_writeBytes]
        repeat' first | (simp only [wW]; done) | (split <;> try simp_all [wW])
  | _ => simp only [StoDead.memInst, StoDead.pureInst, Bool.false_eq_true] at hm

/-! ## What a window's instruction leaves -/

/-- The result of an instruction keeps the address words of `σ`'s blocks. -/
def KeepsAddr (σ : H.State) : H.IRes → Prop
  | .ok _ σ' => σ'.addrOf = σ.addrOf
  | _ => True

theorem evmH_addr {I : ExecutionEnv} {st : H.State} {op : EvmOp} (vs : List H.Val) (hm : memEvm op = true) :
    KeepsAddr st (H.evmH I st op vs) := by
  have hc : op = .mload ∨ op = .mstore ∨ op = .mstore8 ∨ op = .keccak256 ∨ op = .mcopy ∨ op = .calldataCopy ∨
      op = .codeCopy := by
    cases op <;> simp_all [memEvm]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold H.evmH <;>
    simp only [EvmOp.memFree, Bool.false_eq_true, ite_false] <;>
    repeat' first | contradiction | exact trivial | exact rfl | exact addrOf_write .. | split

theorem stepInst_addr (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) {i : HInst}
    (hm : StoDead.memInst i = true) : KeepsAddr st (H.stepInst c I env st i) := by
  cases i with
  | base i =>
    cases i with
    | evm op args =>
      have hm' : memEvm op = true := hm
      rw [stepInst_evm]
      cases args.mapM (H.evalOp env) with
      | none => exact trivial
      | some vs =>
        dsimp only
        by_cases hs : vs.all H.Val.isScalar = true
        · rw [ite_eq_left hs]
          exact evmH_addr vs hm'
        · rw [ite_eq_right hs]
          exact trivial
    | _ =>
      simp only [StoDead.memInst, StoDead.pureInst, Bool.false_eq_true] at hm
      all_goals
        unfold H.stepInst
        dsimp only
        repeat' first | exact trivial | exact rfl | exact addrOf_write .. | split
  | _ => simp only [StoDead.memInst, StoDead.pureInst, Bool.false_eq_true] at hm

/-- The result of an instruction is no exit and no `ub`. -/
def NoHalt : H.IRes → Prop
  | .exit _ => False
  | .ub => False
  | _ => True

/-- A pure instruction neither exits nor is `ub`. -/
theorem stepInst_pure (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) {i : HInst}
    (hp : StoDead.pureInst i = true) : NoHalt (H.stepInst c I env st i) := by
  cases i with
  | base i =>
    cases i <;> simp only [StoDead.pureInst, Bool.false_eq_true] at hp
    all_goals
      unfold H.stepInst
      dsimp only
      repeat' first | exact trivial | split
  | _ => simp only [StoDead.pureInst, Bool.false_eq_true] at hp

theorem pure_mem {i : HInst} (h : StoDead.pureInst i = true) : StoDead.memInst i = true := by
  cases i with
  | base i => cases i <;> simp_all [StoDead.pureInst, StoDead.memInst]
  | _ => simp [StoDead.pureInst] at h

/-- A step's result with the world `w` put in its state. -/
def wR (w : World) : SRes H.Val H.State H.Outcome → SRes H.Val H.State H.Outcome
  | .ok vs σ => .ok vs { σ with world := w }
  | r => r

theorem memInst_steps {s : HStmt} (hm : StoDead.memInst s.inst = true) :
    (∀ ty, s.inst ≠ .base (.alloca ty)) ∧ (∀ ty, s.inst ≠ .objAlloc ty) ∧ ∀ a, s.inst ≠ .base (.malloc a) :=
  ⟨fun _ he => by rw [he] at hm; simp [StoDead.memInst, StoDead.pureInst] at hm,
    fun _ he => by rw [he] at hm; simp [StoDead.memInst, StoDead.pureInst] at hm,
    fun _ he => by rw [he] at hm; simp [StoDead.memInst, StoDead.pureInst] at hm⟩

/-- A statement whose instruction `StoDead.memInst` accepts steps on a state with another world as on the state. -/
theorem hstep_ww {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {σ : H.State} {s : HStmt}
    {R : SRes H.Val H.State H.Outcome} (hm : StoDead.memInst s.inst = true) (h : HStep c I env σ s R) (w : World) :
    HStep c I env { σ with world := w } s (wR w R) := by
  obtain ⟨hna, hno, hnm⟩ := memInst_steps hm
  rcases hstep_of_inst h hna hno hnm with ⟨vs, σ', rfl, hok⟩ | ⟨ex, rfl, hex⟩ | ⟨rfl, hub⟩
  · exact .ok (by rw [stepInst_ww hm, hok]; rfl)
  · exact .exit (by rw [stepInst_ww hm, hex]; rfl)
  · exact .ub (by rw [stepInst_ww hm, hub]; rfl)

/-- Such a statement keeps the world and the address words. -/
theorem hstep_mem_ok {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {σ σ' : H.State} {s : HStmt} {vs : List H.Val}
    (hm : StoDead.memInst s.inst = true) (h : HStep c I env σ s (.ok vs σ')) :
    σ'.world = σ.world ∧ σ'.addrOf = σ.addrOf := by
  obtain ⟨hna, hno, hnm⟩ := memInst_steps hm
  rcases hstep_of_inst h hna hno hnm with ⟨vs', σ'', he, hok⟩ | ⟨ex, he, -⟩ | ⟨he, -⟩
  · cases he
    have h1 := stepInst_ww (c := c) (I := I) (env := env) (σ := σ) (w := σ.world) hm
    change H.stepInst c I env σ s.inst = _ at h1
    have h2 := stepInst_addr c I env σ hm
    rw [hok] at h1 h2
    simp only [wW, H.IRes.ok.injEq] at h1
    exact ⟨(congrArg H.State.world h1.2 :), h2⟩
  · cases he
  · cases he

/-- `H.stepInst` leaves an allocation to `HStep`: it is stuck there. -/
theorem stepInst_alloc {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {σ : H.State} {i : HInst}
    (ha : StoDead.allocInst i = true) : ∃ m, H.stepInst c I env σ i = .stuck m := by
  cases i with
  | base i =>
    cases i <;> simp only [StoDead.allocInst] at ha
    all_goals first
      | exact absurd ha Bool.false_ne_true
      | exact ⟨"an allocation or call outside the relation", by unfold H.stepInst; rfl⟩
  | _ => simp [StoDead.allocInst] at ha

/-- An allocation steps on a state with another world as on the state: it reads no world. -/
theorem hstep_alloc_ww {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {σ : H.State} {s : HStmt}
    {R : SRes H.Val H.State H.Outcome} (ha : StoDead.allocInst s.inst = true) (h : HStep c I env σ s R) (w : World) :
    HStep c I env { σ with world := w } s (wR w R) := by
  cases h with
  | ok h => obtain ⟨m, hm⟩ := stepInst_alloc (c := c) (I := I) (env := env) (σ := σ) ha; rw [hm] at h; cases h
  | exit h => obtain ⟨m, hm⟩ := stepInst_alloc (c := c) (I := I) (env := env) (σ := σ) ha; rw [hm] at h; cases h
  | ub h => obtain ⟨m, hm⟩ := stepInst_alloc (c := c) (I := I) (env := env) (σ := σ) ha; rw [hm] at h; cases h
  | alloca hs hn hadr hf => exact .alloca hs hn hadr hf
  | objAlloc hs => rw [hs] at ha; cases ha
  | malloc hs hv hsc hbud hadr hf => exact .malloc hs hv hsc hbud hadr hf
  | exhausted hs hv hsc hbud => exact .exhausted hs hv hsc hbud

/-- An allocation keeps the world. -/
theorem hstep_alloc_world {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {σ σ' : H.State} {s : HStmt} {vs : List H.Val}
    (ha : StoDead.allocInst s.inst = true) (h : HStep c I env σ s (.ok vs σ')) : σ'.world = σ.world := by
  cases h with
  | ok h => obtain ⟨m, hm⟩ := stepInst_alloc (c := c) (I := I) (env := env) (σ := σ) ha; rw [hm] at h; cases h
  | alloca => rfl
  | objAlloc hs => rw [hs] at ha; cases ha
  | malloc => rfl

theorem uword_congr {σ σ' : H.State} (h : σ'.addrOf = σ.addrOf) : σ'.uword = σ.uword := by
  funext v
  simp only [H.State.uword, H.State.word, h]

/-! ## Slots, results and the storage instructions' steps -/

theorem slotNe_spec {a' a : Operand} (h : slotNe a' a = true) :
    ∃ n' n, a' = .imm 256 n' ∧ a = .imm 256 n ∧ n' < 2 ^ 256 ∧ n < 2 ^ 256 ∧ n' ≠ n := by
  unfold slotNe at h
  split at h
  · rename_i n' n
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    exact ⟨n', n, rfl, rfl, h.1.1, h.1.2, h.2⟩
  · cases h

/-- Slots provably another have other words. -/
theorem slotNe_word {a' a : Operand} (h : slotNe a' a = true) {env : HEnv} {x' x : H.Val} (hx' : H.evalOp env a' = some x')
    (hx : H.evalOp env a = some x) (σ : H.State) : σ.uword x' ≠ σ.uword x := by
  obtain ⟨n', n, rfl, rfl, h1, h2, h3⟩ := slotNe_spec h
  simp only [H.evalOp, Option.some.injEq] at hx hx'
  subst hx hx'
  intro he
  have h4 : (UInt256.ofNat n').toNat = (UInt256.ofNat n).toNat := congrArg UInt256.toNat he
  change n' % 2 ^ 256 = n % 2 ^ 256 at h4
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h4
  exact h3 h4

theorem bindVals_nil {structs : List (String × List Ty)} {env env₁ : HEnv} {ds : List (Nat × Ty)}
    (h : H.bindVals structs env ds [] = some env₁) : env₁ = env := by
  unfold H.bindVals at h
  split at h
  · simp only [List.zip_nil_right, List.foldl_nil, Option.some.injEq] at h
    exact h.symm
  · cases h

theorem stepInst_store {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {σ : H.State} {t : Bool} {a v : Operand}
    {x y : H.Val} (hm : [a, v].mapM (H.evalOp env) = some [x, y]) (hx : x.isScalar = true) (hy : y.isScalar = true) :
    H.stepInst c I env σ (.base (.evm (storeOp t) [a, v])) = if I.perm then
      .ok [] { σ with world := { σ.world with accounts := sStore t I σ.world.accounts (σ.uword x) (σ.uword y) } }
    else .exit .static := by
  rw [stepInst_evm, hm]
  have hall : [x, y].all H.Val.isScalar = true := by simp [hx, hy]
  simp only [hall, ↓reduceIte]
  exact evmH_store I σ t x y

theorem stepInst_load {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {σ : H.State} {t : Bool} {a : Operand} {x : H.Val}
    (hx : H.evalOp env a = some x) (hs : x.isScalar = true) :
    H.stepInst c I env σ (.base (.evm (loadOp t) [a])) = .ok [.int 256 (sWord t I σ.world.accounts (σ.uword x)).toNat] σ := by
  have hm : [a].mapM (H.evalOp env) = some [x] := by simp [hx]
  have hall : [x].all H.Val.isScalar = true := by simp [hs]
  rw [stepInst_evm, hm]
  simp only [hall, ↓reduceIte]
  exact evmH_load I σ t x

end Fe.Sonatina.Stage3.Place.StoWorld
