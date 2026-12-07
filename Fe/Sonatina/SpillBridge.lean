import Fe.Sonatina.SpillExec
import Fe.Sonatina.Quiet
import Fe.Sonatina.SpillLink
import Fe.Sonatina.Spill
import Fe.Sonatina.FrameSafe

/-!
# Link 5: the instrumented run is a run of `ExecSp`

`spilled_run_execSp`: a run of the machine IR with its spills (`runFuncG` under the guard of a
spill plan) that ends is a run of `ExecSp`, or `ExecSp` has a run that ends in the panic
`spillClobbered`.  The plan must be consistent with the reserves, fixed slots and footprints of the
placement record (`spillPlanOk`, `fpClosed`), which is what lets a spill store be a havoc of the
function's reserve, or of its slots where a slot havoc may come, outside the words its callers
protect, and a call protect the words of the caller's reserve and slots that the callee's
footprint misses.  The stores after a statement go into the slot havoc that follows it: a body run
is bridged to a run after a front havoc (`FrontRun`), which the statement before takes, or the
block's start.

The panic case: `ExecSp` stops at a statement that changes a byte of the reserve or of the
protected words, where the instrumented run goes on if the byte is not one it guards.
-/

namespace Fe.Sonatina

open Ethereum Fe Fe.EVM Fe.Sonatina.Steps

/-! ## The guard in terms of bytes -/

theorem readWithPadding_eq_iff {m m' : ByteArray} {a : Nat} :
    m'.readWithPadding a 32 = m.readWithPadding a 32 ↔
      ∀ i < 32, byteAt m' (a + i) = byteAt m (a + i) := by
  constructor
  · intro h i hi
    have := congrArg (fun x : ByteArray => x.data.getD i 0) h
    rwa [Check.readWithPadding_getD _ _ _ _ hi, Check.readWithPadding_getD _ _ _ _ hi] at this
  · intro h
    exact Check.readWithPadding_congr h

/-- The words of two memories at `ws` agree exactly when the bytes of the words do. -/
theorem words_eq_iff {ws : List Nat} {m m' : ByteArray} :
    (∀ p ∈ ws, m'.readWithPadding p 32 = m.readWithPadding p 32) ↔
      ∀ x, InWords ws x → byteAt m' x = byteAt m x := by
  constructor
  · rintro h x ⟨w, hw, h1, h2⟩
    have := readWithPadding_eq_iff.mp (h w hw) (x - w) (by omega)
    rwa [show w + (x - w) = x by omega] at this
  · intro h w hw
    exact readWithPadding_eq_iff.mpr fun i hi => h (w + i) ⟨w, hw, by omega, by omega⟩

/-- What a guarded run does: it returns what the unguarded run does if the words it guards are as
    they were, panics with `spillClobbered` if they are not, and exits as the unguarded run. -/
theorem guarded_exec {α : Type} {ws : List Nat} {x : FeM α} {I : ExecutionEnv} {w : World}
    {r : Except (Exit World) (α × World)} (h : (guarded ws x).exec I w = some r) :
    (∃ a w', x.exec I w = some (.ok (a, w')) ∧
      (∀ p ∈ ws, w'.memory.readWithPadding p 32 = w.memory.readWithPadding p 32) ∧
      r = .ok (a, w')) ∨
    (∃ e, x.exec I w = some (.error e) ∧ r = .error e) ∨
    (∃ a w', x.exec I w = some (.ok (a, w')) ∧
      (∃ p ∈ ws, w'.memory.readWithPadding p 32 ≠ w.memory.readWithPadding p 32) ∧
      r = .error (.panic spillClobbered)) := by
  cases ws with
  | nil =>
    rcases r with e | ⟨a, w'⟩
    · exact Or.inr (Or.inl ⟨e, h, rfl⟩)
    · exact Or.inl ⟨a, w', h, fun _ hp => (List.not_mem_nil hp).elim, rfl⟩
  | cons q qs =>
    unfold guarded at h
    simp only [Fe.M.exec_bind, Fe.M.exec_get] at h
    rcases hx : x.exec I w with _ | e | ⟨a, w₁⟩
    · simp [hx] at h
    · simp only [hx, Option.some.injEq] at h
      exact Or.inr (Or.inl ⟨e, rfl, h.symm⟩)
    · simp only [hx] at h
      split at h
      · next heq =>
        simp only [Fe.M.exec_pure, Option.some.injEq] at h
        exact Or.inl ⟨a, w₁, rfl, fun p hp => List.map_inj_left.mp heq p hp, h.symm⟩
      · next hne =>
        simp only [Fe.M.exec_panic, Option.some.injEq] at h
        refine Or.inr (Or.inr ⟨a, w₁, rfl, ?_, ?_⟩)
        · by_contra hall
          push Not at hall
          exact hne (List.map_inj_left.mpr hall)
        · rw [← h]

/-! ## The instrumented function -/

/-- A block's statements with the stores after each. -/
def expandBody (words : List (Nat × Nat)) (ss : List Stmt) : List Stmt :=
  ss.flatMap fun s => s :: stmtStores words s

/-- The stores at the start of the entry block: the spilled parameters. -/
def paramStores (f : Func) (words : List (Nat × Nat)) (b : Block) : List Stmt :=
  if f.blocks.head?.map (·.id) == some b.id then
    f.params.filterMap fun p => (words.lookup p.1).map (spillStore · (.var p.1))
  else []

/-- Block `b` of `f` as `Func.instrument` makes it. -/
def instrBlock (f : Func) (words : List (Nat × Nat)) (b : Block) : Block :=
  { b with body := paramStores f words b ++ expandBody words b.body ++ edgeStores f words b }

theorem instrument_eq (f : Func) (words : List (Nat × Nat)) :
    f.instrument words = { f with blocks := f.blocks.map (instrBlock f words) } := rfl

theorem instrument_block? (f : Func) (words : List (Nat × Nat)) (id : Nat) :
    (f.instrument words).block? id = (f.block? id).map (instrBlock f words) := by
  rw [instrument_eq]
  unfold Func.block?
  show (f.blocks.map (instrBlock f words)).find? _ = _
  rw [List.find?_map]
  rfl

/-! ## The guard lists and the inserted stores -/

/-- Each word the guard lists name is a spilled word of the plan. -/
def PsWords (p : FuncPlan) (ps : List (List Nat)) : Prop :=
  ∀ i, ∀ q ∈ ps.getD i [], ∃ sp ∈ p, sp.word = q

theorem PsWords.head {p : FuncPlan} {ps : List (List Nat)} (h : PsWords p ps) :
    ∀ q ∈ ps.headD [], ∃ sp ∈ p, sp.word = q := by
  intro q hq
  apply h 0 q
  cases ps <;> simpa using hq

theorem PsWords.tail {p : FuncPlan} {ps : List (List Nat)} (h : PsWords p ps) :
    PsWords p ps.tail := by
  intro i q hq
  apply h (i + 1) q
  cases ps with
  | nil => simpa using hq
  | cons a as => simpa using hq

theorem lookup_map_id_mem {α β γ : Type} [BEq α] [LawfulBEq α] (g : α → β → γ) {n : α} {v : γ} :
    ∀ l : List (α × β), (l.map fun x => (x.1, g x.1 x.2)).lookup n = some v → ∃ y, (n, y) ∈ l ∧ v = g n y
  | [], h => by simp at h
  | (a, b) :: l, h => by
    simp only [List.map_cons, List.lookup] at h
    by_cases hn : n = a
    · subst hn
      simp only [beq_self_eq_true] at h
      exact ⟨b, List.mem_cons_self .., (Option.some.inj h).symm⟩
    · have hn' : (n == a) = false := by simpa using hn
      simp only [hn'] at h
      obtain ⟨y, hy, hv⟩ := lookup_map_id_mem g l h
      exact ⟨y, List.mem_cons_of_mem _ hy, hv⟩

theorem lookup_map_mem {α β γ : Type} [BEq α] [LawfulBEq α] (key : β → α) (X : β → γ) {n : α}
    {v : γ} : ∀ l : List β, (l.map fun b => (key b, X b)).lookup n = some v →
      ∃ b ∈ l, v = X b
  | [], h => by simp at h
  | b :: l, h => by
    simp only [List.map_cons, List.lookup] at h
    by_cases hn : n = key b
    · subst hn
      simp only [beq_self_eq_true] at h
      exact ⟨b, List.mem_cons_self .., (Option.some.inj h).symm⟩
    · have hn' : (n == key b) = false := by simpa using hn
      simp only [hn'] at h
      obtain ⟨b', hb', hv⟩ := lookup_map_mem key X l h
      exact ⟨b', List.mem_cons_of_mem _ hb', hv⟩

/-- The guard lists the plan builds name only the plan's words. -/
theorem guardOf_psWords (p : FuncPlan) (fi : Func) (id : Nat) :
    PsWords p (((p.guardOf fi).lookup id).getD []) := by
  intro i q hq
  cases hlk : (p.guardOf fi).lookup id with
  | none => simp [hlk] at hq
  | some v =>
    rw [hlk] at hq
    unfold FuncPlan.guardOf at hlk
    obtain ⟨b, hb, rfl⟩ := lookup_map_mem (fun b : Block => b.id) _ fi.blocks hlk
    simp only [Option.getD_some] at hq
    rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hq
    cases hz : b.body.zipIdx[i]? with
    | none => simp [hz] at hq
    | some x =>
      simp only [hz, Option.map_some, Option.getD_some] at hq
      obtain ⟨v', -, hq'⟩ := List.mem_filterMap.mp hq
      have hmem := mem_of_lookup hq'
      unfold FuncPlan.words at hmem
      obtain ⟨sp, hsp, h1⟩ := List.mem_map.mp hmem
      exact ⟨sp, hsp, by simpa using congrArg Prod.snd h1⟩

/-- A statement the instrumentation inserted: a spill store at a word of the plan, which
    `storedValue` recognises. -/
def IsStore (fi : Func) (p : FuncPlan) (b : Block) (st : Stmt) : Prop :=
  ∃ a o v, st = spillStore a o ∧ (∃ sp ∈ p, sp.word = a) ∧ storedValue fi p.words b st = some (a, v)

/-! ## A spill store -/

/-- The world after `mstore (ofNat a) v`. -/
def storeWorld (w : World) (a : Nat) (v : UInt256) : World :=
  { w with memory := v.toByteArray.write 0 w.memory (UInt256.ofNat a).toNat 32 }

/-- A store at an immediate address ends, if it ends, with the memory written at the address and
    nothing else changed. -/
theorem runInst_mstore {c : Ctx} {env : Env} {bits a : Nat} {o : Operand} {I : ExecutionEnv}
    {w : World} {r : Except (Exit World) (List Val × World)}
    (h : (runInst c env (.evm .mstore [.imm bits a, o])).exec I w = some r) :
    ∃ v : UInt256, r = .ok ([], storeWorld w a v) := by
  have hi : evalWord env (.imm bits a) = pure (UInt256.ofNat a) := by
    simp [evalWord, evalInt, evalOperand]
  simp only [runInst, List.mapM_cons, List.mapM_nil, hi, pure_bind, Fe.M.exec_bind,
    bind_assoc] at h
  rcases hx : (evalWord env o).exec I w with _ | r1
  · simp [hx] at h
  · obtain ⟨v, rfl⟩ := (QuietM.evalWord env o) I w r1 hx
    simp only [hx, pure_bind, Fe.M.exec_pure, EvmOp.run, Fe.EVM.mstore, Fe.M.exec_bind,
      Fe.M.exec_modify, Option.some.injEq] at h
    exact ⟨v, h.symm⟩

/-- A spill store ends, if it ends, with the memory written at its word and nothing else changed. -/
theorem runInst_spillStore {c : Ctx} {env : Env} {a : Nat} {o : Operand} {I : ExecutionEnv}
    {w : World} {r : Except (Exit World) (List Val × World)}
    (h : (runInst c env (spillStore a o).inst).exec I w = some r) :
    ∃ v : UInt256, r = .ok ([], storeWorld w a v) :=
  runInst_mstore h

/-- A spill store at a word within the ranges `Rs` that no protected word meets changes memory only
    in `Rs` outside the protected words. -/
theorem store_havoc {Rs : List (Nat × Nat)} {inh : List Nat} {a : Nat} {v : UInt256} {w : World}
    (ha : a + 32 < 2 ^ 32) (hr : ∃ r ∈ Rs, r.1 ≤ a ∧ a + 32 ≤ r.2)
    (hinh : ∀ x ∈ inh, x + 32 ≤ a ∨ a + 32 ≤ x) :
    Havoc Rs inh w (storeWorld w a v) := by
  have hn : (UInt256.ofNat a).toNat = a := by
    simp only [UInt256.ofNat, UInt256.toNat]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (show a < 2 ^ 32 by omega) (by norm_num [UInt256.size]))
  refine ⟨rfl, fun b hb => ?_⟩
  unfold byteAt storeWorld at hb
  simp only [hn] at hb
  rw [write_getD] at hb
  by_cases hin : a ≤ b ∧ b < a + 32
  · refine ⟨?_, ?_⟩
    · obtain ⟨r, hr', h1, h2⟩ := hr
      exact ⟨r, hr', by omega, by omega⟩
    · rintro ⟨x, hx, h1, h2⟩
      have := hinh x hx
      omega
  · rw [if_neg hin] at hb
    exact absurd rfl hb

/-! ## The instrumented module -/

theorem paramStores_nil (f : Func) (b : Block) : paramStores f [] b = [] := by
  unfold paramStores
  split <;> simp

theorem expandBody_nil (ss : List Stmt) : expandBody [] ss = ss := by
  unfold expandBody stmtStores
  simp

theorem edgeStores_nil (f : Func) (b : Block) : edgeStores f [] b = [] := by
  unfold edgeStores
  split
  · split
    · simp
    · rfl
  · rfl

/-- The instrumentation under no spilled value is the function. -/
theorem instrument_nil (f : Func) : f.instrument [] = f := by
  rw [instrument_eq]
  have : f.blocks.map (instrBlock f []) = f.blocks := by
    conv_rhs => rw [← List.map_id f.blocks]
    refine List.map_congr_left fun b _ => ?_
    simp [instrBlock, paramStores_nil, expandBody_nil, edgeStores_nil]
  rw [this]

/-- The function of the instrumented module that `f` becomes: instrumented by the plan's entry for it,
    if it has one. -/
def instrFunc (plan : SpillPlan) (f : Func) : Func :=
  match plan.lookup f.name with
  | some p => f.instrument p.words
  | none => f

theorem instrFunc_name (plan : SpillPlan) (f : Func) : (instrFunc plan f).name = f.name := by
  unfold instrFunc
  cases plan.lookup f.name <;> rfl

theorem instrument_funcs (plan : SpillPlan) (m : Module) :
    (m.instrument plan).funcs = if plan.isEmpty then m.funcs else m.funcs.map (instrFunc plan) := by
  unfold Module.instrument
  split <;> rfl

/-- The function the instrumented module has under `name`: the module's, instrumented by the
    plan's entry for it (none: not at all). -/
theorem instrument_func? (plan : SpillPlan) (m : Module) (name : String) :
    (m.instrument plan).func? name =
      (m.func? name).map fun f => f.instrument ((plan.lookup name).getD []).words := by
  unfold Module.func?
  rw [instrument_funcs]
  have hl : ∀ f : Func, f.name = name → instrFunc plan f =
      f.instrument ((plan.lookup name).getD []).words := by
    intro f hf
    subst hf
    unfold instrFunc
    cases plan.lookup f.name with
    | none => simp [instrument_nil, FuncPlan.words]
    | some p => rfl
  split
  · next hemp =>
    have : plan = [] := List.isEmpty_iff.mp hemp
    subst this
    cases hf : m.funcs.find? (fun f => f.name == name) with
    | none => rfl
    | some f => simp [instrument_nil, FuncPlan.words]
  · rw [List.find?_map]
    have hp : ((fun f : Func => f.name == name) ∘ instrFunc plan) = (fun f : Func => f.name == name) := by
      funext f
      simp only [Function.comp, instrFunc_name]
    rw [hp]
    cases hf : m.funcs.find? (fun f => f.name == name) with
    | none => rfl
    | some f =>
      have hfn : f.name = name := by simpa using List.find?_some hf
      simp only [Option.map_some]
      rw [hl f hfn]

/-- The guard the plan builds for `name` is its entry's, over the instrumented function. -/
theorem guard_lookup_some {plan : SpillPlan} {m' : Module} {name : String} {p : FuncPlan}
    {fi : Func} (hp : plan.lookup name = some p) (hfi : m'.func? name = some fi) :
    (plan.guard m').lookup name = some (p.guardOf fi) := by
  induction plan with
  | nil => simp at hp
  | cons e rest ih =>
    obtain ⟨n0, p0⟩ := e
    by_cases h0 : name = n0
    · subst h0
      have hp0 : p0 = p := by simpa [List.lookup] using hp
      subst hp0
      simp [SpillPlan.guard, List.filterMap_cons, hfi, List.lookup]
    · have hn : (name == n0) = false := by simpa using h0
      have hp' : rest.lookup name = some p := by simpa [List.lookup, hn] using hp
      have := ih hp'
      unfold SpillPlan.guard at this ⊢
      cases hf0 : m'.func? n0 with
      | none => simpa [List.filterMap_cons, hf0] using this
      | some f0 => simpa [List.filterMap_cons, hf0, List.lookup, hn] using this

theorem guard_lookup_none {plan : SpillPlan} {m' : Module} {name : String}
    (hp : plan.lookup name = none) : (plan.guard m').lookup name = none := by
  induction plan with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨n0, p0⟩ := e
    have hn : (name == n0) = false := by
      cases h : name == n0
      · rfl
      · simp [List.lookup, h] at hp
    have hp' : rest.lookup name = none := by simpa [List.lookup, hn] using hp
    have := ih hp'
    unfold SpillPlan.guard at this ⊢
    cases hf0 : m'.func? n0 with
    | none => simpa [List.filterMap_cons, hf0] using this
    | some f0 => simpa [List.filterMap_cons, hf0, List.lookup, hn] using this

/-! ## What the checks give about a function -/

theorem find?_false {α : Type} : ∀ l : List α, l.find? (fun _ => false) = none
  | [] => rfl
  | a :: l => by simp [List.find?_cons, find?_false l]

theorem storedValue_nil (f : Func) (b : Block) (s : Stmt) : storedValue f [] b s = none := by
  unfold storedValue
  split
  · next o w =>
    simp only [Option.map_eq_none_iff]
    split
    · next v => simp [storedValue.phiAt, find?_false]; split <;> simp
    · simp [storedValue.phiAt, find?_false]; split <;> simp
  · rfl

theorem stmtsOk_nil_words (f : Func) (sl : List Nat) (b : Block) (fp : RangeTable) :
    ∀ L : List Stmt, Block.stmtsOk f [] sl b fp L [] = true
  | [] => rfl
  | s :: L => by
    simp only [Block.stmtsOk, storedValue_nil, List.headD_nil, List.all_nil, Bool.and_true,
      Bool.or_true, List.tail_nil]
    cases s.inst <;> simpa using stmtsOk_nil_words f sl b fp L

theorem slotStoresAt_nil_words (sl : List Nat) : ∀ (ok : Bool) (ss : List Stmt),
    slotStoresAt [] sl ok ss = true
  | _, [] => rfl
  | ok, s :: ss => by
    have h0 : stmtStores [] s = [] := by simp [stmtStores]
    simp [slotStoresAt, h0, slotStoresAt_nil_words sl _ ss]

theorem slotStoresOk_nil_words (f : Func) (sl : List Nat) : f.slotStoresOk [] sl = true := by
  simp [Func.slotStoresOk, slotStoresAt_nil_words, edgeStores_nil]

/-- What `spillPlanOk` gives about function `name` of `m`, instrumented by its plan entry. -/
theorem fn_facts {plan : SpillPlan} {m : Module} {res : RangeTable} {slots : SlotTable}
    {fp : RangeTable} {name : String} {f : Func}
    (hok : spillPlanOk plan m res slots fp = true) (hf : m.func? name = some f) :
    (∀ sp ∈ (plan.lookup name).getD [], ((∃ r ∈ res.get name, wordIn r sp.word = true) ∨
      sp.word ∈ slots.get name) ∧ sp.word + 32 < 2 ^ 32) ∧
    f.slotStoresOk ((plan.lookup name).getD []).words (slots.get name) = true ∧
    (∀ b ∈ (f.instrument ((plan.lookup name).getD []).words).blocks,
      Block.stmtsOk (f.instrument ((plan.lookup name).getD []).words)
        ((plan.lookup name).getD []).words (slots.get name) b fp b.body
        (Guard.at (plan.guard (m.instrument plan)) name b.id) = true) ∧
    (∀ id, PsWords ((plan.lookup name).getD []) (Guard.at (plan.guard (m.instrument plan)) name id)) := by
  have hfi : (m.instrument plan).func? name =
      some (f.instrument ((plan.lookup name).getD []).words) := by
    rw [instrument_func?, hf]; rfl
  cases hp : plan.lookup name with
  | none =>
    have hg : (plan.guard (m.instrument plan)).lookup name = none := guard_lookup_none hp
    simp only [Guard.at, hg, Option.bind_none, Option.getD_none]
    refine ⟨fun sp hsp => by simp at hsp, slotStoresOk_nil_words _ _, fun b hb => ?_,
      fun id i q hq => by simp at hq⟩
    exact stmtsOk_nil_words _ _ _ _ _
  | some p =>
    have hmem : (name, p) ∈ plan := mem_of_lookup hp
    have h1 := List.all_eq_true.mp hok (name, p) hmem
    simp only [hf] at h1
    unfold Func.spillOk at h1
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
      List.contains_iff_mem, decide_eq_true_eq] at h1
    have hg := guard_lookup_some hp hfi
    simp only [hp, Option.getD_some, Guard.at, hg, Option.bind_some]
    exact ⟨fun sp hsp => h1.1.1 sp hsp, h1.1.2, fun b hb => h1.2 b hb,
      fun id => guardOf_psWords _ _ _⟩

/-- A spill store keeps the words that miss its own. -/
theorem store_words_kept {a : Nat} {v : UInt256} {w : World} {ws : List Nat} (ha : a + 32 < 2 ^ 32)
    (hws : ∀ q ∈ ws, q + 32 ≤ a ∨ a + 32 ≤ q) :
    ∀ p ∈ ws, (storeWorld w a v).memory.readWithPadding p 32 = w.memory.readWithPadding p 32 := by
  have hn : (UInt256.ofNat a).toNat = a := by
    simp only [UInt256.ofNat, UInt256.toNat]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (show a < 2 ^ 32 by omega) (by norm_num [UInt256.size]))
  apply words_eq_iff.mpr
  intro x ⟨q, hq, h1, h2⟩
  unfold byteAt storeWorld
  simp only [hn]
  rw [write_getD]
  rw [if_neg]
  have := hws q hq
  omega

/-- A run of statements after a front slot havoc, which is a havoc of the reserve where `sl` is
    false: what the instrumented statements from some point on are bridged to. -/
def FrontRun (E : SpEnv) (name : String) (inh : List Nat) (sl : Bool) (env : Env) (ss : List Stmt)
    (w : World) (r : Except (Exit World) (Env × World)) : Prop :=
  ∃ out w₀, SlotHavoc E name inh w w₀ ∧ (sl = false → Havoc (E.Res name) inh w w₀) ∧
    ExecSpBody E (ExecSp E) name inh sl env ss w₀ out ∧
    (out = r ∨ out = .error (.panic spillClobbered))

/-- A run of statements from `w` is one after a front havoc. -/
theorem FrontRun.of_run {E : SpEnv} {name : String} {inh : List Nat} {sl : Bool} {env : Env}
    {ss : List Stmt} {w : World} {r out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E (ExecSp E) name inh sl env ss w out)
    (hr : out = r ∨ out = .error (.panic spillClobbered)) : FrontRun E name inh sl env ss w r :=
  ⟨out, w, Havoc.refl _ _ _, fun _ => Havoc.refl _ _ _, D, hr⟩

/-- The case of a spill store at the head of the instrumented statements: a havoc of the reserve,
    or of the slots where a slot havoc may come, then the rest. -/
theorem store_case {E : SpEnv} {name : String} {inh : List Nat} {sl : Bool} {ps : List (List Nat)}
    {env : Env} {ss rest : List Stmt} {a : Nat} {o : Operand} {w : World}
    {F : List Nat → List (List Nat) → Env → List Stmt → FeM Env}
    {r : Except (Exit World) (Env × World)}
    (ha : a + 32 < 2 ^ 32)
    (hr : (∃ r ∈ E.Res name, r.1 ≤ a ∧ a + 32 ≤ r.2) ∨ (a ∈ E.Slots name ∧ sl = true))
    (hinh : ∀ x ∈ inh, x + 32 ≤ a ∨ a + 32 ≤ x) (hps : ∀ q ∈ ps.headD [], q + 32 ≤ a ∨ a + 32 ≤ q)
    (hrest : ∀ w', ∀ r', (F inh ps.tail env rest).exec E.I w' = some r' →
        FrontRun E name inh sl env ss w' r')
    (h : ((guarded (inh ++ ps.headD []) (runInst E.c env (spillStore a o).inst)) >>= fun vals =>
        Fe.Sonatina.bind env (spillStore a o).dsts vals >>= fun env' => F inh ps.tail env' rest).exec
          E.I w = some r) :
    FrontRun E name inh sl env ss w r := by
  rw [Fe.M.exec_bind] at h
  rcases hx : (guarded (inh ++ ps.headD []) (runInst E.c env (spillStore a o).inst)).exec E.I w
    with _ | r1
  · rw [hx] at h; cases h
  · rw [hx] at h
    have hdis : ∀ q ∈ inh ++ ps.headD [], q + 32 ≤ a ∨ a + 32 ≤ q := fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · exact hinh q hq
      · exact hps q hq
    rcases guarded_exec hx with ⟨a1, w1, hx1, -, rfl⟩ | ⟨e, hx1, rfl⟩ | ⟨a1, w1, hx1, ⟨p, hp, hne⟩, rfl⟩
    · obtain ⟨v, hv⟩ := runInst_spillStore hx1
      obtain ⟨rfl, rfl⟩ : a1 = [] ∧ w1 = storeWorld w a v := by
        simpa [Except.ok.injEq, Prod.mk.injEq] using hv
      simp only [spillStore, Fe.Sonatina.bind, List.length_nil, beq_self_eq_true, if_true,
        List.zip_nil_left, List.foldl_nil, Fe.M.exec_pure] at h
      obtain ⟨out, w₀, hv₀, hvr₀, hout, hrel⟩ := hrest _ r h
      have hs : SlotHavoc E name inh w (storeWorld w a v) := by
        refine store_havoc ha ?_ hinh
        rcases hr with ⟨r, hr, h1, h2⟩ | ⟨hx, -⟩
        · exact ⟨r, List.mem_append_left _ hr, h1, h2⟩
        · exact ⟨(a, a + 32), List.mem_append_right _ (List.mem_map_of_mem hx), le_rfl, le_rfl⟩
      refine ⟨out, w₀, hs.trans hv₀, fun hsl => ?_, hout, hrel⟩
      have hres : ∃ r ∈ E.Res name, r.1 ≤ a ∧ a + 32 ≤ r.2 := by
        rcases hr with hr | ⟨-, ht⟩
        · exact hr
        · rw [hsl] at ht; cases ht
      exact (store_havoc ha hres hinh).trans (hvr₀ hsl)
    · obtain ⟨v, hv⟩ := runInst_spillStore hx1
      cases hv
    · obtain ⟨v, hv⟩ := runInst_spillStore hx1
      obtain ⟨rfl, rfl⟩ : a1 = [] ∧ w1 = storeWorld w a v := by
        simpa [Except.ok.injEq, Prod.mk.injEq] using hv
      exact absurd (store_words_kept (v := v) (w := w) ha hdis p hp) hne

/-- The bytes of a word a guard saw change are not kept. -/
theorem not_kept_of_words {E : SpEnv} {name : String} {inh ws : List Nat} {s : Stmt} {w w' : World}
    (hws : ∀ q ∈ ws, (∃ r ∈ E.Res name, r.1 ≤ q ∧ q + 32 ≤ r.2) ∨
      (q ∈ E.Slots name ∧ s.slotWrite = false))
    (hne : ∃ p ∈ inh ++ ws, w'.memory.readWithPadding p 32 ≠ w.memory.readWithPadding p 32) :
    ¬ Kept (KeptBy E name inh s) w w' := by
  intro hk
  obtain ⟨p, hp, hne⟩ := hne
  apply hne
  apply readWithPadding_eq_iff.mpr
  intro i hi
  apply hk (p + i)
  rcases List.mem_append.mp hp with hp | hp
  · exact Or.inl ⟨p, hp, by omega, by omega⟩
  · rcases hws p hp with ⟨r, hr, h1, h2⟩ | ⟨hx, hsw⟩
    · exact Or.inr (Or.inl ⟨r, hr, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨hsw, p, hx, by omega, by omega⟩)

/-- The case of an original statement that is no call. -/
theorem stmt_case {E : SpEnv} {name : String} {inh : List Nat} {sl : Bool} {ps : List (List Nat)}
    {env : Env} {s : Stmt} {rest ss' : List Stmt} {w : World}
    {F : List Nat → List (List Nat) → Env → List Stmt → FeM Env}
    {r : Except (Exit World) (Env × World)}
    (hc : ∀ g args, s.inst ≠ .call g args)
    (hguard : ∀ vals w1, (runInst E.c env s.inst).exec E.I w = some (.ok (vals, w1)) →
      (∃ p ∈ inh ++ ps.headD [], w1.memory.readWithPadding p 32 ≠ w.memory.readWithPadding p 32) →
      ¬ Kept (KeptBy E name inh s) w w1)
    (hrest : ∀ env' w1, Kept (KeptBy E name inh s) w w1 →
      ∀ r', (F inh ps.tail env' rest).exec E.I w1 = some r' →
        FrontRun E name inh (sl && !s.slotWrite) env' ss' w1 r')
    (h : ((guarded (inh ++ ps.headD []) (runInst E.c env s.inst)) >>= fun vals =>
        Fe.Sonatina.bind env s.dsts vals >>= fun env' => F inh ps.tail env' rest).exec
          E.I w = some r) :
    FrontRun E name inh sl env (s :: ss') w r := by
  rw [Fe.M.exec_bind] at h
  rcases hx : (guarded (inh ++ ps.headD []) (runInst E.c env s.inst)).exec E.I w with _ | r1
  · rw [hx] at h; cases h
  · rw [hx] at h
    rcases guarded_exec hx with ⟨vals, w1, hx1, -, rfl⟩ | ⟨e, hx1, rfl⟩ |
        ⟨vals, w1, hx1, hne, rfl⟩
    · simp only [Fe.M.exec_bind] at h
      rcases hb : (Fe.Sonatina.bind env s.dsts vals).exec E.I w1 with _ | r2
      · rw [hb] at h; cases h
      · rw [hb] at h
        obtain ⟨env', rfl⟩ := (QuietM.bindEnv env s.dsts vals) E.I w1 r2 hb
        by_cases hk : Kept (KeptBy E name inh s) w w1
        · obtain ⟨out, w₀, hv₀, hvr₀, hout, hrel⟩ := hrest env' w1 hk r h
          obtain ⟨w₂, hs, hsl, hout'⟩ := ExecSpBody.front hv₀ hvr₀ hout
          exact .of_run (ExecSpBody.step hc hx1 hk hb hs hsl hout') hrel
        · exact .of_run (ExecSpBody.clobber hc hx1 hk) (Or.inr rfl)
    · simp only [Option.some.injEq] at h
      exact .of_run (ExecSpBody.exit hc hx1) (Or.inl h)
    · simp only [Option.some.injEq] at h
      exact .of_run (ExecSpBody.clobber hc hx1 (hguard vals w1 hx1 hne)) (Or.inl h)

/-- The arguments of a call are evaluated without changing the world. -/
theorem call_decomp {α : Type} {env : Env} {args : List Operand} {k : List Val → FeM α}
    {I : ExecutionEnv} {w : World} {rc : Except (Exit World) (α × World)}
    (h : (do let vs ← args.mapM (evalOperand env); k vs : FeM α).exec I w = some rc) :
    ∃ vs, (args.mapM (evalOperand env)).exec I w = some (.ok (vs, w)) ∧ (k vs).exec I w = some rc := by
  rw [Fe.M.exec_bind] at h
  rcases hm : (args.mapM (evalOperand env)).exec I w with _ | r0
  · rw [hm] at h; cases h
  · rw [hm] at h
    obtain ⟨vs, rfl⟩ := (QuietM.mapM (QuietM.evalOperand env) args) I w r0 hm
    exact ⟨vs, rfl, h⟩

/-- The case of a call statement. -/
theorem call_case {E : SpEnv} {name : String} {inh : List Nat} {sl : Bool} {ps : List (List Nat)}
    {env : Env} {s : Stmt} {g : String} {args : List Operand} {rest ss' : List Stmt} {w : World}
    {F : List Nat → List (List Nat) → Env → List Stmt → FeM Env}
    {G : List Nat → String → List Val → FeM (List Val)}
    {r : Except (Exit World) (Env × World)}
    (hi : s.inst = .call g args)
    (hws : ∀ q ∈ ps.headD [], (∃ r ∈ E.Res name, r.1 ≤ q ∧ q + 32 ≤ r.2) ∨ q ∈ E.Slots name)
    (hdis : ∀ q ∈ ps.headD [], ∀ r ∈ E.FP g, r.2 ≤ q ∨ q + 32 ≤ r.1)
    (hinh : ∀ x ∈ inh, ∀ q ∈ E.FP g, q.2 ≤ x ∨ x + 32 ≤ q.1)
    (hG : ∀ inh' vs w r, (∀ x ∈ inh', ∀ q ∈ E.FP g, q.2 ≤ x ∨ x + 32 ≤ q.1) →
      (G inh' g vs).exec E.I w = some r →
        ∃ r', ExecSp E inh' g vs w r' ∧ (r' = r ∨ r' = .error (.panic spillClobbered)))
    (hrest : ∀ vals w1 env', (Fe.Sonatina.bind env s.dsts vals).exec E.I w1 = some (.ok (env', w1)) →
      ∀ r', (F inh ps.tail env' rest).exec E.I w1 = some r' → FrontRun E name inh sl env' ss' w1 r')
    (h : ((guarded (inh ++ ps.headD []) (do
          let vs ← args.mapM (evalOperand env)
          G (inh ++ ps.headD []) g vs)) >>= fun vals =>
        Fe.Sonatina.bind env s.dsts vals >>= fun env' => F inh ps.tail env' rest).exec
          E.I w = some r) :
    FrontRun E name inh sl env (s :: ss') w r := by
  have hinh' : ∀ x ∈ inh ++ ps.headD [], ∀ q ∈ E.FP g, q.2 ≤ x ∨ x + 32 ≤ q.1 := fun x hx q hq => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hinh x hx q hq
    · exact hdis x hx q hq
  rw [Fe.M.exec_bind] at h
  rcases hx : (guarded (inh ++ ps.headD []) (do
      let vs ← args.mapM (evalOperand env)
      G (inh ++ ps.headD []) g vs)).exec E.I w with _ | r1
  · rw [hx] at h; cases h
  · rw [hx] at h
    rcases guarded_exec hx with ⟨vals, w1, hx1, hkept, rfl⟩ | ⟨e, hx1, rfl⟩ |
        ⟨vals, w1, hx1, hne, rfl⟩
    · obtain ⟨vs, ha, hc⟩ := call_decomp hx1
      obtain ⟨r'', hg, hrel⟩ := hG _ vs w _ hinh' hc
      rcases hrel with rfl | rfl
      · simp only [Fe.M.exec_bind] at h
        rcases hb : (Fe.Sonatina.bind env s.dsts vals).exec E.I w1 with _ | r2
        · rw [hb] at h; cases h
        · rw [hb] at h
          obtain ⟨env', rfl⟩ := (QuietM.bindEnv env s.dsts vals) E.I w1 r2 hb
          obtain ⟨out, w₀, hv₀, hvr₀, hout, hrel⟩ := hrest vals w1 env' hb r h
          obtain ⟨w₂, hs, hsl, hout'⟩ := ExecSpBody.front hv₀ hvr₀ hout
          exact .of_run (ExecSpBody.call hi ha hws hdis hg hb hs hsl hout') hrel
      · exact .of_run (ExecSpBody.callExit hi ha hws hdis hg) (Or.inr rfl)
    · obtain ⟨vs, ha, hc⟩ := call_decomp hx1
      obtain ⟨r'', hg, hrel⟩ := hG _ vs w _ hinh' hc
      simp only [Option.some.injEq] at h
      rcases hrel with rfl | rfl
      · exact .of_run (ExecSpBody.callExit hi ha hws hdis hg) (Or.inl h)
      · exact .of_run (ExecSpBody.callExit hi ha hws hdis hg) (Or.inr rfl)
    · obtain ⟨vs, ha, hc⟩ := call_decomp hx1
      obtain ⟨r'', hg, hrel⟩ := hG _ vs w _ hinh' hc
      simp only [Option.some.injEq] at h
      rcases hrel with rfl | rfl
      · obtain ⟨p, hp, hne⟩ := hne
        exact absurd ((words_eq_iff (m := w.memory) (m' := w1.memory)).mpr
          (ExecSp.kept hg _ _ rfl) p hp) hne
      · exact .of_run (ExecSpBody.callExit hi ha hws hdis hg) (Or.inr rfl)

/-- What `fpClosed` gives about function `name` of `m`. -/
theorem fpClosed_facts {m : Module} {res fp : RangeTable} {slots : SlotTable}
    {name : String} {f : Func} (hcl : fpClosed m res slots fp = true) (hf : m.func? name = some f) :
    (∀ r ∈ res.get name, r ∈ fp.get name) ∧ (∀ x ∈ slots.get name, (x, x + 32) ∈ fp.get name) ∧
    ∀ b ∈ f.blocks, ∀ s ∈ b.body, ∀ g args, s.inst = .call g args →
      (fp.lookup g).isSome = true ∧ ∀ q ∈ fp.get g, q ∈ fp.get name := by
  have hmem : f ∈ m.funcs := List.mem_of_find?_eq_some hf
  have hn : f.name = name := by simpa using List.find?_some hf
  have h1 := List.all_eq_true.mp hcl f hmem
  subst hn
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h1
  refine ⟨fun r hr => h1.1.1.2 r hr, fun x hx => h1.1.2 x hx, fun b hb s hs g args hi => ?_⟩
  have h2 := h1.2 b hb s hs
  simp only [hi, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h2
  exact ⟨h2.1, h2.2⟩

theorem mem_words {p : FuncPlan} {v w : Nat} (h : (v, w) ∈ p.words) : ∃ sp ∈ p, sp.word = w := by
  unfold FuncPlan.words at h
  obtain ⟨sp, hsp, h1⟩ := List.mem_map.mp h
  exact ⟨sp, hsp, by simpa using congrArg Prod.snd h1⟩

theorem storedValue_var {fi : Func} {words : List (Nat × Nat)} {b : Block} {v w : Nat}
    (h : words.contains (v, w) = true) :
    storedValue fi words b (spillStore w (.var v)) = some (w, v) := by
  have hm := List.contains_iff_mem.mp h
  simp [storedValue, spillStore, hm]

/-- A store of a spilled value at its word is an inserted store. -/
theorem isStore_lookup {fi : Func} {p : FuncPlan} {b : Block} {v w : Nat}
    (h : p.words.lookup v = some w) : IsStore fi p b (spillStore w (.var v)) := by
  have hm : (v, w) ∈ p.words := mem_of_lookup h
  obtain ⟨sp, hsp, hsw⟩ := mem_words hm
  exact ⟨w, .var v, v, rfl, ⟨sp, hsp, hsw⟩, storedValue_var (List.contains_iff_mem.mpr hm)⟩

/-- The stores after a statement are inserted stores. -/
theorem stmtStores_isStore {fi : Func} {p : FuncPlan} {b : Block} {s st : Stmt}
    (hst : st ∈ stmtStores p.words s) : IsStore fi p b st := by
  unfold stmtStores at hst
  obtain ⟨d, -, hd⟩ := List.mem_filterMap.mp hst
  cases hl : p.words.lookup d.1 with
  | none => simp [hl] at hd
  | some w =>
    simp only [hl, Option.map_some, Option.some.injEq] at hd
    subst hd
    exact isStore_lookup hl

/-- The stores of the spilled parameters are inserted stores. -/
theorem paramStores_isStore {fi : Func} {p : FuncPlan} {b : Block} {f : Func} {b0 : Block}
    {st : Stmt} (hst : st ∈ paramStores f p.words b0) : IsStore fi p b st := by
  unfold paramStores at hst
  split at hst
  · obtain ⟨d, -, hd⟩ := List.mem_filterMap.mp hst
    cases hl : p.words.lookup d.1 with
    | none => simp [hl] at hd
    | some w =>
      simp only [hl, Option.map_some, Option.some.injEq] at hd
      subst hd
      exact isStore_lookup hl
  · simp at hst

/-- A statement `storedValue` recognises stores a word of the plan at an immediate address. -/
theorem storedValue_some {f : Func} {words : List (Nat × Nat)} {b : Block} {s : Stmt} {a v : Nat}
    (h : storedValue f words b s = some (a, v)) :
    (v, a) ∈ words ∧ ∃ bits o, s.inst = .evm .mstore [.imm bits a, o] := by
  unfold storedValue at h
  split at h
  · next bits w o heq =>
    obtain ⟨v', hv', hvw⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hvw
    obtain ⟨hw, hvv⟩ := hvw
    subst hw hvv
    refine ⟨?_, bits, o, heq⟩
    have hphi : ∀ x, storedValue.phiAt f words b w o = some x → (x, w) ∈ words := by
      intro x hx
      unfold storedValue.phiAt at hx
      split at hx
      · obtain ⟨sb, -, hsb⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨phi, hphi, rfl⟩ := Option.map_eq_some_iff.mp hsb
        have := List.find?_some hphi
        simp only [Bool.and_eq_true, List.contains_iff_mem] at this
        exact this.1
      · cases hx
    split at hv'
    · split at hv'
      · next hc =>
        cases hv'
        exact List.contains_iff_mem.mp hc
      · exact hphi _ hv'
    · exact hphi _ hv'
  · cases h

/-! ## The induction -/

/-- The entry of the plan for `name`, empty if it has none. -/
def planOf (plan : SpillPlan) (name : String) : FuncPlan := (plan.lookup name).getD []

/-- What the bridge asks of the plan, the reserves, the slot words and the footprints.  Here the
    slot table is empty. -/
structure BridgeHyp (plan : SpillPlan) (m : Module) (E : SpEnv) (res : RangeTable)
    (slots : SlotTable) (fp : RangeTable) : Prop where
  hm : E.m = m
  hres : ∀ n, E.Res n = res.get n
  hslots : ∀ n, E.Slots n = slots.get n
  hfp : ∀ n, E.FP n = fp.get n
  hok : spillPlanOk plan m res slots fp = true
  hcl : fpClosed m res slots fp = true

/-- What is left of a block's statements: an original statement, with the stores that follow it, or a
    store the instrumentation inserted. -/
inductive Item where
  | orig (s : Stmt)
  | store (st : Stmt)

/-- The instrumented statements of an item. -/
def Item.stmts (words : List (Nat × Nat)) : Item → List Stmt
  | .orig s => s :: stmtStores words s
  | .store st => [st]

/-- The instrumented statements of a list of items. -/
def flatten (words : List (Nat × Nat)) (Q : List Item) : List Stmt := Q.flatMap (Item.stmts words)

/-- The original statements of a list of items. -/
def origs (Q : List Item) : List Stmt :=
  Q.filterMap fun | .orig s => some s | .store _ => none

/-- An item is an original statement of the block, or an inserted store. -/
def ItemOk (fi : Func) (p : FuncPlan) (b : Block) (b0 : Block) : Item → Prop
  | .orig s => s ∈ b0.body
  | .store st => IsStore fi p b st

theorem ItemOk.of_store {fi : Func} {p : FuncPlan} {b b0 : Block} {st : Stmt}
    (h : IsStore fi p b st) : ItemOk fi p b b0 (.store st) := h

theorem ItemOk.of_orig {fi : Func} {p : FuncPlan} {b b0 : Block} {s : Stmt} (h : s ∈ b0.body) :
    ItemOk fi p b b0 (.orig s) := h

/-- The block `b0` of function `name` with the instrumented body `L` as the items `Q`. -/
structure BodyK {plan : SpillPlan} {m : Module} {E : SpEnv} {res fp : RangeTable}
    {slots : SlotTable} (H : BridgeHyp plan m E res slots fp) (inh : List Nat)
    (ps : List (List Nat)) (L : List Stmt) where
  name : String
  f : Func
  b0 : Block
  Q : List Item
  hf : m.func? name = some f
  hb0 : b0 ∈ f.blocks
  hQ : ∀ it ∈ Q, ItemOk (f.instrument (planOf plan name).words) (planOf plan name)
    (instrBlock f (planOf plan name).words b0) b0 it
  hL : L = flatten (planOf plan name).words Q
  hsafe : Block.stmtsOk (f.instrument (planOf plan name).words) (planOf plan name).words
    (slots.get name) (instrBlock f (planOf plan name).words b0) fp L ps = true
  hpsw : PsWords (planOf plan name) ps
  hinh : ∀ x ∈ inh, ∀ q ∈ E.FP name, q.2 ≤ x ∨ x + 32 ≤ q.1

/-- The stores of the items at the slot words `sl` come where a slot havoc may, from `ok`: no
    original statement before them writes at an immediate address below `64` (`slotStoresAt`). -/
def SlotOk (words : List (Nat × Nat)) (sl : List Nat) : Bool → List Item → Prop
  | _, [] => True
  | ok, .store st :: Q => (slotStore sl st = true → ok = true) ∧ SlotOk words sl ok Q
  | ok, .orig s :: Q =>
    ((stmtStores words s).any (slotStore sl) = true → (ok && !s.slotWrite) = true) ∧
      SlotOk words sl (ok && !s.slotWrite) Q

theorem SlotOk.stores {words : List (Nat × Nat)} {sl : List Nat} :
    ∀ (X : List Stmt) {ok : Bool} {Q : List Item}, (∀ st ∈ X, slotStore sl st = true → ok = true) →
      SlotOk words sl ok Q → SlotOk words sl ok (X.map Item.store ++ Q)
  | [], _, _, _, hQ => hQ
  | st :: X, _, _, hX, hQ => ⟨hX st (List.mem_cons_self ..),
    SlotOk.stores X (fun st' h => hX st' (List.mem_cons_of_mem _ h)) hQ⟩

theorem SlotOk.stores_inv {words : List (Nat × Nat)} {sl : List Nat} :
    ∀ (X : List Stmt) {ok : Bool} {Q : List Item}, SlotOk words sl ok (X.map Item.store ++ Q) →
      SlotOk words sl ok Q
  | [], _, _, h => h
  | _ :: X, _, _, h => SlotOk.stores_inv X h.2

/-- The items of a block's statements and the stores at its end, from `slotStoresAt`. -/
theorem SlotOk.block {words : List (Nat × Nat)} {sl : List Nat} :
    ∀ (ss : List Stmt) {ok : Bool} {E' : List Stmt}, slotStoresAt words sl ok ss = true →
      (∀ st ∈ E', slotStore sl st = true → (ok && !ss.any Stmt.slotWrite) = true) →
      SlotOk words sl ok (ss.map Item.orig ++ E'.map Item.store)
  | [], _, E', _, hE => by simpa using SlotOk.stores E' (Q := []) (by simpa using hE) trivial
  | s :: ss, ok, E', h, hE => by
    simp only [slotStoresAt, Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨fun hany => ?_, SlotOk.block ss h.2 fun st hst hs => ?_⟩
    · rcases h.1 with h1 | h1
      · simpa using h1
      · simp [hany] at h1
    · have := hE st hst hs
      simp only [List.any_cons, Bool.not_or, Bool.and_assoc] at this ⊢
      exact this

/-- What a body run is bridged to: from a world where the stores at slot words come where a slot
    havoc may, a run of the original statements after a front havoc. -/
def BodyConcl {plan : SpillPlan} {m : Module} {E : SpEnv} {res fp : RangeTable} {slots : SlotTable}
    {H : BridgeHyp plan m E res slots fp} {inh : List Nat} {ps : List (List Nat)} {L : List Stmt}
    (K : BodyK H inh ps L) (env : Env) (w : World) (r : Except (Exit World) (Env × World)) : Prop :=
  ∀ sl, SlotOk (planOf plan K.name).words (E.Slots K.name) sl K.Q →
    FrontRun E K.name inh sl env (origs K.Q) w r

theorem operand_beq_self (o : Operand) : (o == o) = true := by
  cases o <;> simp [BEq.beq, instBEqOperand.beq]

/-- The edge store of a phi is recognised by `storedValue`. -/
theorem storedValue_edge {f : Func} {words : List (Nat × Nat)} {b0 sb : Block} {d : Nat}
    {phi : Phi} {w : Nat} {o : Operand} {k : Nat}
    (hterm : b0.term = .jump d) (hsb : f.block? d = some sb) (hphi : phi ∈ sb.phis)
    (hl : words.lookup phi.dst = some w) (hinc : phi.incoming.find? (·.2 == b0.id) = some (o, k)) :
    ∃ v, storedValue (f.instrument words) words (instrBlock f words b0) (spillStore w o) =
      some (w, v) := by
  have hc : words.contains (phi.dst, w) = true := List.contains_iff_mem.mpr (mem_of_lookup hl)
  have hphiAt : ∃ v, storedValue.phiAt (f.instrument words) words (instrBlock f words b0) w o =
      some v := by
    unfold storedValue.phiAt
    have hterm' : (instrBlock f words b0).term = .jump d := hterm
    rw [hterm']
    dsimp only
    rw [instrument_block?, hsb]
    simp only [Option.map_some, Option.bind_some, instrBlock]
    have : (sb.phis.find? fun phi' => words.contains (phi'.dst, w) &&
        (phi'.incoming.find? (·.2 == b0.id)).any (·.1 == o)).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨phi, hphi, by simp [mem_of_lookup hl, hinc, operand_beq_self]⟩
    cases hfind : (sb.phis.find? fun phi' => words.contains (phi'.dst, w) &&
        (phi'.incoming.find? (·.2 == b0.id)).any (·.1 == o)) with
    | none => rw [hfind] at this; cases this
    | some phi' => exact ⟨phi'.dst, rfl⟩
  obtain ⟨v, hv⟩ := hphiAt
  cases o with
  | var x =>
    by_cases hx : words.contains (x, w) = true
    · exact ⟨x, by simp [storedValue, spillStore, List.contains_iff_mem.mp hx]⟩
    · have hx' : (x, w) ∉ words := fun h => hx (List.contains_iff_mem.mpr h)
      exact ⟨v, by simp [storedValue, spillStore, hx', hv]⟩
  | imm bits n => exact ⟨v, by simp [storedValue, spillStore, hv]⟩

/-- The stores of the spilled phis at the end of a block are inserted stores. -/
theorem edgeStores_isStore {f : Func} {p : FuncPlan} {b0 : Block} {st : Stmt}
    (hst : st ∈ edgeStores f p.words b0) :
    IsStore (f.instrument p.words) p (instrBlock f p.words b0) st := by
  unfold edgeStores at hst
  split at hst
  · next d hd =>
    split at hst
    · next sb hsb =>
      obtain ⟨phi, hphi, hst⟩ := List.mem_filterMap.mp hst
      split at hst
      · next w v k hl hinc =>
        split at hst
        · cases hst
        · simp only [Option.some.injEq] at hst
          subst hst
          obtain ⟨v', hv'⟩ := storedValue_edge (f := f) hd hsb hphi hl hinc
          obtain ⟨sp, hsp, hsw⟩ := mem_words (mem_of_lookup hl)
          exact ⟨w, .var v, v', rfl, ⟨sp, hsp, hsw⟩, hv'⟩
      · next w bits n k hl hinc =>
        simp only [Option.some.injEq] at hst
        subst hst
        obtain ⟨v', hv'⟩ := storedValue_edge (f := f) hd hsb hphi hl hinc
        obtain ⟨sp, hsp, hsw⟩ := mem_words (mem_of_lookup hl)
        exact ⟨w, .imm bits n, v', rfl, ⟨sp, hsp, hsw⟩, hv'⟩
      · cases hst
    · cases hst
  · cases hst

/-- A spilled word of the plan is a whole word of the function's reserve or one of its slot words,
    which no protected word meets. -/
theorem word_facts {plan : SpillPlan} {m : Module} {E : SpEnv} {res : RangeTable}
    {slots : SlotTable} {fp : RangeTable} (H : BridgeHyp plan m E res slots fp) {name : String}
    {f : Func} (hf : m.func? name = some f)
    {inh : List Nat} (hinh : ∀ x ∈ inh, ∀ q ∈ E.FP name, q.2 ≤ x ∨ x + 32 ≤ q.1) {a : Nat}
    (hsp : ∃ sp ∈ planOf plan name, sp.word = a) :
    a + 32 < 2 ^ 32 ∧ ((∃ r ∈ E.Res name, r.1 ≤ a ∧ a + 32 ≤ r.2) ∨ a ∈ E.Slots name) ∧
      ∀ x ∈ inh, x + 32 ≤ a ∨ a + 32 ≤ x := by
  obtain ⟨sp, hsp, rfl⟩ := hsp
  obtain ⟨⟨r, hr, hw⟩ | hsl, hb⟩ := (fn_facts H.hok hf).1 sp hsp
  · simp only [wordIn, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hrfp : r ∈ E.FP name := by
      rw [H.hfp]; exact (fpClosed_facts H.hcl hf).1 r hr
    refine ⟨hb, Or.inl ⟨r, by rw [H.hres]; exact hr, hw.1, hw.2⟩, fun x hx => ?_⟩
    have := hinh x hx r hrfp
    omega
  · have hrfp : (sp.word, sp.word + 32) ∈ E.FP name := by
      rw [H.hfp]; exact (fpClosed_facts H.hcl hf).2.1 _ hsl
    refine ⟨hb, Or.inr (by rw [H.hslots]; exact hsl), fun x hx => ?_⟩
    have := hinh x hx _ hrfp
    simp only at this
    omega

/-- The words a guard list names are whole words of the reserve or slot words. -/
theorem psw_res {plan : SpillPlan} {m : Module} {E : SpEnv} {res fp : RangeTable}
    {slots : SlotTable} (H : BridgeHyp plan m E res slots fp) {name : String} {f : Func}
    (hf : m.func? name = some f)
    {inh : List Nat} (hinh : ∀ x ∈ inh, ∀ q ∈ E.FP name, q.2 ≤ x ∨ x + 32 ≤ q.1)
    {ps : List (List Nat)} (hpsw : PsWords (planOf plan name) ps) :
    ∀ q ∈ ps.headD [], (∃ r ∈ E.Res name, r.1 ≤ q ∧ q + 32 ≤ r.2) ∨ q ∈ E.Slots name :=
  fun q hq => (word_facts H hf hinh (hpsw.head q hq)).2.1

theorem spillStore_inst (a : Nat) (o : Operand) :
    (spillStore a o).inst = .evm .mstore [.imm 256 a, o] := rfl

theorem flatten_store_map (words : List (Nat × Nat)) (X : List Stmt) (Q : List Item) :
    flatten words (X.map Item.store ++ Q) = X ++ flatten words Q := by
  simp [flatten, Item.stmts, List.flatMap_append, List.flatMap_map]

theorem origs_store_map (X : List Stmt) (Q : List Item) : origs (X.map Item.store ++ Q) = origs Q := by
  simp [origs, List.filterMap_append, List.filterMap_map]

theorem admissible_execIn {α : Type} (I₀ : ExecutionEnv)
    (Q : World → Except (Exit World) (α × World) → Prop) :
    Lean.Order.admissible (fun x : FeM α => ∀ w r, x.exec I₀ w = some r → Q w r) :=
  Lean.Order.admissible_apply (β := fun _ => StateT World (ExceptT (Exit World) Option) α)
    (fun I y => ∀ w r, y w = some r → Q w r) I₀
    (Lean.Order.admissible_pi_apply (β := fun _ => ExceptT (Exit World) Option (α × World))
      (fun w z => ∀ r, z = some r → Q w r) fun w =>
      Lean.Order.admissible_pi _ fun r => Lean.Order.admissible_flatOrder _ (fun h => by cases h))

/-! ## Terminators -/

/-- A block's terminator, continuing with `K` at the block it jumps to: the match of `runBlocksG`. -/
def blockTail (K : Env → Nat → FeM (List Val)) (env : Env) : Term → FeM (List Val)
  | .jump dest => K env dest
  | .br cond nz z => do
    let (_, v) ← evalInt env cond
    K env (if v != 0 then nz else z)
  | .brTable s default cases => do
    let (_, v) ← evalInt env s
    let vals ← cases.mapM fun (o, dest) => return ((← evalInt env o).2, dest)
    match (vals.find? (·.1 == v)).map (·.2) <|> default with
    | some dest => K env dest
    | none => stuck
  | .ret values => values.mapM (evalOperand env)
  | .evmReturn a l => do
    let e ← returnData (← evalWord env a) (← evalWord env l)
    nomatch e
  | .evmRevert a l => do
    let e ← revertData (← evalWord env a) (← evalWord env l)
    nomatch e
  | .evmStop => do
    let e ← stopCall
    nomatch e
  | .evmInvalid => do
    let e ← trap
    nomatch e
  | .evmSelfDestruct a => do
    let e ← Fe.EVM.selfdestruct (← evalWord env a)
    nomatch e
  | .unreachable => do
    let e ← trap
    nomatch e

theorem blockTail_iter (K : Env → Nat → FeM (List Val)) (env : Env) (t : Term) :
    blockTail K env t = (runTerm env t >>= fun
      | .goto env' dest => K env' dest
      | .done vals => pure vals) := by
  cases t <;> simp only [blockTail, runTerm, bind_assoc, pure_bind]
  all_goals first
    | rfl
    | (congr 1; funext x; rcases x; simp only [pure_bind]; done)
    | (simp only [bind_pure]; done)
    | (congr 1; funext x; congr 1; funext vals
       split <;> rename_i h <;> simp only [h, pure_bind] <;> rfl)

/-- A terminator that ends in `r` either fails, returns, or goes to a block whose run ends in `r`,
    with the world and environment unchanged. -/
theorem blockTail_spec (K : Env → Nat → FeM (List Val)) (env : Env) (t : Term) {I : ExecutionEnv}
    {w : World} {r : Except (Exit World) (List Val × World)}
    (h : (blockTail K env t).exec I w = some r) :
    (∃ e, (runTerm env t).exec I w = some (.error e) ∧ r = .error e) ∨
    (∃ vals, (runTerm env t).exec I w = some (.ok (.done vals, w)) ∧ r = .ok (vals, w)) ∨
    (∃ dest, (runTerm env t).exec I w = some (.ok (.goto env dest, w)) ∧
      (K env dest).exec I w = some r) := by
  rw [blockTail_iter, Fe.M.exec_bind] at h
  rcases hx : (runTerm env t).exec I w with _ | (e | ⟨n, w₁⟩) <;> rw [hx] at h
  · simp at h
  · simp only [Option.some.injEq] at h
    exact Or.inl ⟨e, rfl, h.symm⟩
  · obtain ⟨rfl, hn⟩ := runTerm_okQ env t I w n w₁ hx
    cases n with
    | goto env' d =>
      have := hn env' d rfl
      subst this
      exact Or.inr (Or.inr ⟨d, rfl, h⟩)
    | done vals =>
      simp only [Fe.M.exec_pure, Option.some.injEq] at h
      exact Or.inr (Or.inl ⟨vals, rfl, h.symm⟩)

section motives

variable {plan : SpillPlan} {m : Module} {E : SpEnv} {res fp : RangeTable} {slots : SlotTable}
  (H : BridgeHyp plan m E res slots fp)

/-- Calls are bridged. -/
def FuncMotive (G : List Nat → String → List Val → FeM (List Val)) : Prop :=
  ∀ inh name args, (∀ x ∈ inh, ∀ q ∈ E.FP name, q.2 ≤ x ∨ x + 32 ≤ q.1) →
    ∀ w r, (G inh name args).exec E.I w = some r →
      ∃ r', ExecSp E inh name args w r' ∧ (r' = r ∨ r' = .error (.panic spillClobbered))

/-- Bodies are bridged. -/
def BodyMotive (F : List Nat → List (List Nat) → Env → List Stmt → FeM Env) : Prop :=
  ∀ inh ps env L (K : BodyK H inh ps L) w r, (F inh ps env L).exec E.I w = some r →
    BodyConcl K env w r

/-- The function of a run of blocks. -/
structure BlocksK (inh : List Nat) (fi : Func) where
  name : String
  f : Func
  hf : m.func? name = some f
  hfi : fi = f.instrument (planOf plan name).words
  hinh : ∀ x ∈ inh, ∀ q ∈ E.FP name, q.2 ≤ x ∨ x + 32 ≤ q.1

/-- Runs of blocks are bridged. -/
def BlocksMotive (F : List Nat → Func → Env → Option Nat → Nat → FeM (List Val)) : Prop :=
  ∀ inh fi env prev id (K : BlocksK (plan := plan) (m := m) (E := E) inh fi) w r,
    (F inh fi env prev id).exec E.I w = some r →
      ∃ out, ExecSpBlocks E (ExecSp E) K.f inh env prev id w out ∧
        (out = r ∨ out = .error (.panic spillClobbered))

theorem body_adm : Lean.Order.admissible (BodyMotive H) := by
  unfold BodyMotive
  exact Lean.Order.admissible_pi_apply (β := fun _ => List (List Nat) → Env → List Stmt → FeM Env)
    (fun inh G => ∀ ps env L (K : BodyK H inh ps L) w r, (G ps env L).exec E.I w = some r →
      BodyConcl K env w r) fun inh =>
    Lean.Order.admissible_pi_apply (β := fun _ => Env → List Stmt → FeM Env)
      (fun ps G => ∀ env L (K : BodyK H inh ps L) w r, (G env L).exec E.I w = some r →
        BodyConcl K env w r) fun ps =>
      Lean.Order.admissible_pi_apply (β := fun _ => List Stmt → FeM Env)
        (fun env G => ∀ L (K : BodyK H inh ps L) w r, (G L).exec E.I w = some r →
          BodyConcl K env w r) fun env =>
        Lean.Order.admissible_pi_apply (β := fun _ => FeM Env)
          (fun L G => ∀ (K : BodyK H inh ps L) w r, G.exec E.I w = some r → BodyConcl K env w r)
          fun L => Lean.Order.admissible_pi _ fun K => admissible_execIn E.I _

theorem func_adm : Lean.Order.admissible (FuncMotive (E := E)) := by
  unfold FuncMotive
  exact Lean.Order.admissible_pi_apply (β := fun _ => String → List Val → FeM (List Val))
    (fun inh G => ∀ name args, (∀ x ∈ inh, ∀ q ∈ E.FP name, q.2 ≤ x ∨ x + 32 ≤ q.1) →
      ∀ w r, (G name args).exec E.I w = some r →
        ∃ r', ExecSp E inh name args w r' ∧ (r' = r ∨ r' = .error (.panic spillClobbered)))
    fun inh => Lean.Order.admissible_pi_apply (β := fun _ => List Val → FeM (List Val))
      (fun name G => ∀ args, (∀ x ∈ inh, ∀ q ∈ E.FP name, q.2 ≤ x ∨ x + 32 ≤ q.1) →
        ∀ w r, (G args).exec E.I w = some r →
          ∃ r', ExecSp E inh name args w r' ∧ (r' = r ∨ r' = .error (.panic spillClobbered)))
      fun name => Lean.Order.admissible_pi_apply (β := fun _ => FeM (List Val))
        (fun args G => (∀ x ∈ inh, ∀ q ∈ E.FP name, q.2 ≤ x ∨ x + 32 ≤ q.1) →
          ∀ w r, G.exec E.I w = some r →
            ∃ r', ExecSp E inh name args w r' ∧ (r' = r ∨ r' = .error (.panic spillClobbered)))
        fun args => Lean.Order.admissible_pi _ fun _ => admissible_execIn E.I _

set_option synthInstance.maxSize 1024 in
theorem blocks_adm : Lean.Order.admissible (BlocksMotive (plan := plan) (m := m) (E := E)) := by
  unfold BlocksMotive
  exact Lean.Order.admissible_pi_apply (β := fun _ => Func → Env → Option Nat → Nat → FeM (List Val))
    (fun inh G => ∀ fi env prev id (K : BlocksK (plan := plan) (m := m) (E := E) inh fi) w r,
      (G fi env prev id).exec E.I w = some r →
        ∃ out, ExecSpBlocks E (ExecSp E) K.f inh env prev id w out ∧
          (out = r ∨ out = .error (.panic spillClobbered))) fun inh =>
    Lean.Order.admissible_pi_apply (β := fun _ => Env → Option Nat → Nat → FeM (List Val))
      (fun fi G => ∀ env prev id (K : BlocksK (plan := plan) (m := m) (E := E) inh fi) w r,
        (G env prev id).exec E.I w = some r →
          ∃ out, ExecSpBlocks E (ExecSp E) K.f inh env prev id w out ∧
            (out = r ∨ out = .error (.panic spillClobbered))) fun fi =>
      Lean.Order.admissible_pi_apply (β := fun _ => Option Nat → Nat → FeM (List Val))
        (fun env G => ∀ prev id (K : BlocksK (plan := plan) (m := m) (E := E) inh fi) w r,
          (G prev id).exec E.I w = some r →
            ∃ out, ExecSpBlocks E (ExecSp E) K.f inh env prev id w out ∧
              (out = r ∨ out = .error (.panic spillClobbered))) fun env =>
        Lean.Order.admissible_pi_apply (β := fun _ => Nat → FeM (List Val))
          (fun prev G => ∀ id (K : BlocksK (plan := plan) (m := m) (E := E) inh fi) w r,
            (G id).exec E.I w = some r →
              ∃ out, ExecSpBlocks E (ExecSp E) K.f inh env prev id w out ∧
                (out = r ∨ out = .error (.panic spillClobbered))) fun prev =>
          Lean.Order.admissible_pi_apply (β := fun _ => FeM (List Val))
            (fun id G => ∀ (K : BlocksK (plan := plan) (m := m) (E := E) inh fi) w r,
              G.exec E.I w = some r →
                ∃ out, ExecSpBlocks E (ExecSp E) K.f inh env prev id w out ∧
                  (out = r ∨ out = .error (.panic spillClobbered)))
            fun id => Lean.Order.admissible_pi _ fun K => admissible_execIn E.I _

theorem body_step (F : List Nat → List (List Nat) → Env → List Stmt → FeM Env)
    (G : List Nat → String → List Val → FeM (List Val))
    (hF : BodyMotive H F) (hG : FuncMotive (E := E) G) :
    BodyMotive H (fun inh ps env x =>
      match x with
      | [] => pure env
      | s :: rest =>
        let ws := inh ++ ps.headD []
        do
        let vals ←
          guarded ws
              (match s.inst with
              | Inst.call callee args => do
                let __do_lift ← List.mapM (evalOperand env) args
                G ws callee __do_lift
              | inst => runInst E.c env inst)
        let __do_lift ← Fe.Sonatina.bind env s.dsts vals
        F inh ps.tail __do_lift rest) := by
  intro inh ps env L K w r hr
  obtain ⟨name, f, b0, Q, hf, hb0, hQ, hL, hsafe, hpsw, hinh⟩ := K
  subst hL
  unfold BodyConcl
  intro sl hsl
  rcases Q with _ | ⟨it, Q'⟩
  · simp only [flatten, List.flatMap_nil] at hr
    simp only [Fe.M.exec_pure, Option.some.injEq] at hr
    exact .of_run (by simpa [origs] using ExecSpBody.nil) (Or.inl hr)
  · cases it with
    | store st =>
      obtain ⟨a, o, v, rfl, hsp, hsv⟩ := hQ (.store st) (List.mem_cons_self ..)
      simp only [flatten, Item.stmts, List.flatMap_cons, List.singleton_append] at hr hsafe
      split at hr
      · next heq => simp [spillStore] at heq
      · next hnc =>
        obtain ⟨ha, hres, hinha⟩ := word_facts H hf hinh hsp
        simp only [Block.stmtsOk, hsv, spillStore_inst, Bool.and_eq_true, List.all_eq_true,
          Bool.or_eq_true, decide_eq_true_eq] at hsafe
        obtain ⟨⟨hps, -⟩, hsafe'⟩ := hsafe
        have hres' : (∃ r ∈ E.Res name, r.1 ≤ a ∧ a + 32 ≤ r.2) ∨ (a ∈ E.Slots name ∧ sl = true) :=
          hres.imp_right fun hx => ⟨hx, hsl.1 (by
            simp [slotStore, spillStore, hx])⟩
        exact store_case (E := E) (name := name) (inh := inh) (ps := ps) (env := env)
          (ss := origs Q') (rest := flatten (planOf plan name).words Q') (a := a) (o := o) (w := w)
          (F := F) (r := r) ha hres' hinha hps (fun w' r' hr' => hF inh ps.tail env
            (flatten (planOf plan name).words Q')
            ⟨name, f, b0, Q', hf, hb0, fun it hit => hQ it (List.mem_cons_of_mem _ hit), rfl,
              hsafe', hpsw.tail, hinh⟩ w' r' hr' sl hsl.2) hr
    | orig s0 =>
      have hs0 : s0 ∈ b0.body := hQ (.orig s0) (List.mem_cons_self ..)
      simp only [flatten, Item.stmts, List.flatMap_cons, List.cons_append] at hr hsafe
      have hsl' : SlotOk (planOf plan name).words (E.Slots name) (sl && !s0.slotWrite)
          ((stmtStores (planOf plan name).words s0).map Item.store ++ Q') :=
        SlotOk.stores _ (fun st hst hs => hsl.1 (List.any_eq_true.mpr ⟨st, hst, hs⟩)) hsl.2
      have hrest : ∀ env' w1 r', (F inh ps.tail env'
          (stmtStores (planOf plan name).words s0 ++
            List.flatMap (Item.stmts (planOf plan name).words) Q')).exec E.I w1 = some r' →
          ∀ sl', SlotOk (planOf plan name).words (E.Slots name) sl'
            ((stmtStores (planOf plan name).words s0).map Item.store ++ Q') →
          FrontRun E name inh sl' env' (origs Q') w1 r' := by
        intro env' w1 r' hr' sl' hsl''
        have hsafe' : Block.stmtsOk (Func.instrument (planOf plan name).words f)
            (planOf plan name).words (slots.get name) (instrBlock f (planOf plan name).words b0) fp
            (stmtStores (planOf plan name).words s0 ++
              List.flatMap (Item.stmts (planOf plan name).words) Q') ps.tail = true := by
          simp only [Block.stmtsOk, Bool.and_eq_true] at hsafe
          exact hsafe.2
        have := hF inh ps.tail env'
          (stmtStores (planOf plan name).words s0 ++
            List.flatMap (Item.stmts (planOf plan name).words) Q')
          ⟨name, f, b0, (stmtStores (planOf plan name).words s0).map Item.store ++ Q', hf, hb0,
            fun it hit => by
              rcases List.mem_append.mp hit with hit | hit
              · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hit
                exact stmtStores_isStore hst
              · exact hQ it (List.mem_cons_of_mem _ hit),
            (flatten_store_map _ _ _).symm, hsafe', hpsw.tail, hinh⟩ w1 r' hr' sl' hsl''
        simpa [origs_store_map] using this
      split at hr
      · next callee args heq =>
        have hcf := ((fpClosed_facts H.hcl hf).2.2 b0 hb0 s0 hs0 callee args heq).2
        have hsafe2 := hsafe
        simp only [Block.stmtsOk, heq, Bool.and_eq_true, List.all_eq_true] at hsafe2
        obtain ⟨⟨-, hdis⟩, -⟩ := hsafe2
        have := call_case (E := E) (name := name) (inh := inh) (sl := sl) (ps := ps) (env := env)
          (s := s0)
          (g := callee) (args := args) (rest := stmtStores (planOf plan name).words s0 ++
            List.flatMap (Item.stmts (planOf plan name).words) Q') (ss' := origs Q') (w := w)
          (F := F) (G := G) (r := r) heq (psw_res H hf hinh hpsw)
          (fun q hq r hr => by
            have := hdis q hq
            simp only [List.all_eq_true, wordMiss, Bool.or_eq_true, decide_eq_true_eq] at this
            rw [H.hfp] at hr
            exact this r hr)
          (fun x hx q hq => by
            have hq' : q ∈ E.FP name := by
              rw [H.hfp] at hq ⊢
              exact hcf q hq
            exact hinh x hx q hq')
          (fun inh' vs w r hinh' hexec => hG inh' callee vs hinh' w r hexec)
          (fun vals w1 env' hb r' hr' => hrest env' w1 r' hr' _
            (by rwa [Stmt.slotWrite_call heq, Bool.not_false, Bool.and_true] at hsl')) hr
        exact this
      · next hnc =>
        -- A guard that sees a change: a word of the reserve, or a slot word the statement may not
        -- write; a statement `storedValue` recognises writes none of its guarded words.
        have hguard : ∀ vals w1, (runInst E.c env s0.inst).exec E.I w = some (.ok (vals, w1)) →
            (∃ p ∈ inh ++ ps.headD [],
              w1.memory.readWithPadding p 32 ≠ w.memory.readWithPadding p 32) →
            ¬ Kept (KeptBy E name inh s0) w w1 := by
          intro vals w1 hx hne
          have hsafe2 := hsafe
          simp only [Block.stmtsOk, Bool.and_eq_true] at hsafe2
          have hpw := psw_res H hf hinh hpsw
          cases hsv : storedValue (Func.instrument (planOf plan name).words f)
              (planOf plan name).words (instrBlock f (planOf plan name).words b0) s0 with
          | none =>
            rw [hsv] at hsafe2
            simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
              Bool.not_eq_true'] at hsafe2
            refine not_kept_of_words (fun q hq => ?_) hne
            rcases hpw q hq with hr' | hx
            · exact Or.inl hr'
            · rcases hsafe2.1.1 with hsw | hall
              · exact Or.inr ⟨hx, hsw⟩
              · have := hall q hq
                rw [H.hslots] at hx
                simp [hx] at this
          | some av =>
            obtain ⟨a, v⟩ := av
            obtain ⟨hav, bits, o, hi⟩ := storedValue_some hsv
            rw [hsv] at hsafe2
            simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsafe2
            obtain ⟨ha, -, hinha⟩ := word_facts H hf hinh (mem_words hav)
            rw [hi] at hx
            obtain ⟨v', hv'⟩ := runInst_mstore hx
            obtain ⟨-, rfl⟩ : vals = [] ∧ w1 = storeWorld w a v' := by
              simpa [Except.ok.injEq, Prod.mk.injEq] using hv'
            obtain ⟨p, hp, hne⟩ := hne
            refine absurd (store_words_kept ha (fun q hq => ?_) p hp) hne
            rcases List.mem_append.mp hq with hq | hq
            · exact hinha q hq
            · exact hsafe2.1.1 q hq
        exact stmt_case (E := E) (name := name) (inh := inh) (sl := sl) (ps := ps) (env := env)
          (s := s0)
          (rest := stmtStores (planOf plan name).words s0 ++
            List.flatMap (Item.stmts (planOf plan name).words) Q') (ss' := origs Q') (w := w)
          (F := F) (r := r) (fun g args h => hnc g args h) hguard
          (fun env' w1 _ r' hr' => hrest env' w1 r' hr' _ hsl') hr

include H in
theorem func_step (F3 : List Nat → Func → Env → Option Nat → Nat → FeM (List Val))
    (hB : BlocksMotive (plan := plan) (m := m) (E := E) F3) :
    FuncMotive (E := E) (fun inh name args =>
      guarded inh
        (match (m.instrument plan).func? name with
        | some f =>
          match f.blocks.head? with
          | some entry => do
            let env ← Fe.Sonatina.bind ∅ f.params args
            F3 inh f env none entry.id
          | x => stuck
        | x => stuck)) := by
  intro inh name args hinh w r hr
  have core : ∀ r0, (match (m.instrument plan).func? name with
        | some f =>
          match f.blocks.head? with
          | some entry => do
            let env ← Fe.Sonatina.bind ∅ f.params args
            F3 inh f env none entry.id
          | x => stuck
        | x => stuck).exec E.I w = some r0 →
      ∃ r', ExecSp E inh name args w r' ∧ (r' = r0 ∨ r' = .error (.panic spillClobbered)) := by
    intro r0 hx
    rcases hfi : (m.instrument plan).func? name with _ | fi
    · simp [hfi, stuck] at hx
    · rw [hfi] at hx
      simp only at hx
      rw [instrument_func?] at hfi
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hfi
      rcases hh : (Func.instrument ((plan.lookup name).getD []).words f).blocks.head? with _ | entry
      · simp [hh, stuck] at hx
      · rw [hh] at hx
        simp only at hx
        rw [Fe.M.exec_bind] at hx
        rcases hb : (Fe.Sonatina.bind ∅ (Func.instrument ((plan.lookup name).getD []).words f).params
          args).exec E.I w with _ | rb
        · rw [hb] at hx; cases hx
        · rw [hb] at hx
          obtain ⟨env₀, rfl⟩ := (QuietM.bindEnv _ _ _) E.I w rb hb
          obtain ⟨out, hblocks, hrel⟩ := hB inh _ env₀ none entry.id
            ⟨name, f, hf, rfl, hinh⟩ w r0 hx
          have hh' : f.blocks.head?.map (instrBlock f ((plan.lookup name).getD []).words) =
              some entry := by
            rw [instrument_eq] at hh
            simpa [List.head?_map] using hh
          obtain ⟨e0, he0, rfl⟩ := Option.map_eq_some_iff.mp hh'
          exact ⟨out, ExecSp.run ⟨f, e0, env₀, by rw [H.hm]; exact hf, he0, hb, hblocks⟩, hrel⟩
  rcases guarded_exec hr with ⟨vals, w', hx, hkept, rfl⟩ | ⟨e, hx, rfl⟩ | ⟨vals, w', hx, hne, rfl⟩
  · exact core _ hx
  · exact core _ hx
  · obtain ⟨r', hr', hrel⟩ := core _ hx
    rcases hrel with rfl | rfl
    · obtain ⟨p, hp, hne⟩ := hne
      exact absurd ((words_eq_iff (m := w.memory) (m' := w'.memory)).mpr
        (ExecSp.kept hr' _ _ rfl) p hp) hne
    · exact ⟨_, hr', Or.inr rfl⟩

theorem flatten_blockQ (words : List (Nat × Nat)) (T E' ss : List Stmt) :
    flatten words (T.map Item.store ++ (ss.map Item.orig ++ E'.map Item.store)) =
      T ++ expandBody words ss ++ E' := by
  simp [flatten, Item.stmts, expandBody, List.flatMap_append, List.flatMap_map, Function.comp_def]

theorem origs_blockQ (T E' ss : List Stmt) :
    origs (T.map Item.store ++ (ss.map Item.orig ++ E'.map Item.store)) = ss := by
  simp [origs, List.filterMap_append, List.filterMap_map, Function.comp_def]

include H in
theorem blocks_step (F : List Nat → List (List Nat) → Env → List Stmt → FeM Env)
    (F3 : List Nat → Func → Env → Option Nat → Nat → FeM (List Val))
    (hF : BodyMotive H F) (hB : BlocksMotive (plan := plan) (m := m) (E := E) F3) :
    BlocksMotive (plan := plan) (m := m) (E := E) (fun inh f env prev id =>
      match f.block? id with
      | some b => do
        let env ← enter env prev b
        let env ← F inh (Guard.at (plan.guard (m.instrument plan)) f.name id) env b.body
        blockTail (fun env' d => F3 inh f env' (some id) d) env b.term
      | none => stuck) := by
  intro inh fi env prev id K w r hr
  obtain ⟨name, f, hf, hfi, hinh⟩ := K
  subst hfi
  have hn : f.name = name := by simpa using List.find?_some hf
  show ∃ out, ExecSpBlocks E (ExecSp E) f inh env prev id w out ∧ _
  beta_reduce at hr
  rw [instrument_block?] at hr
  rcases hbl : f.block? id with _ | b0
  · rw [hbl] at hr
    simp [stuck] at hr
  · rw [hbl] at hr
    simp only [Option.map_some] at hr
    have hb0 : b0 ∈ f.blocks := List.mem_of_find?_eq_some hbl
    have hid : b0.id = id := by simpa using List.find?_some hbl
    have hnm : (Func.instrument (planOf plan name).words f).name = name := hn
    rw [hnm] at hr
    rw [Fe.M.exec_bind] at hr
    rcases hen : (enter env prev b0).exec E.I w with _ | rb
    · rw [show enter env prev (instrBlock f (planOf plan name).words b0) = enter env prev b0 from
        rfl, hen] at hr
      cases hr
    · rw [show enter env prev (instrBlock f (planOf plan name).words b0) = enter env prev b0 from
        rfl, hen] at hr
      obtain ⟨env₁, rfl⟩ := (QuietM.enter env prev b0) E.I w rb hen
      dsimp only at hr
      rw [Fe.M.exec_bind] at hr
      have hsafe := (fn_facts H.hok hf).2.2.1 (instrBlock f (planOf plan name).words b0)
        (by rw [instrument_eq]; exact List.mem_map_of_mem hb0)
      rw [show (instrBlock f (planOf plan name).words b0).id = id from hid] at hsafe
      have hpsw := (fn_facts H.hok hf).2.2.2 id
      -- The stores at slot words come where a slot havoc may (`slotStoresOk`).
      have hslb := List.all_eq_true.mp (fn_facts H.hok hf).2.1 b0 hb0
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false] at hslb
      rw [← H.hslots] at hslb
      have hslA := hslb.1
      have hslE : ∀ st ∈ edgeStores f (planOf plan name).words b0,
          slotStore (E.Slots name) st = true → (true && !b0.body.any Stmt.slotWrite) = true := by
        intro st hst hs
        rcases hslb.2 with h | h
        · simp only [Bool.true_and, Bool.not_eq_true', List.any_eq_false]
          intro x hx; simpa using h x hx
        · exact absurd hs (by simpa using h st hst)
      rcases hbody : (F inh (Guard.at (plan.guard (m.instrument plan)) name id) env₁
          (instrBlock f (planOf plan name).words b0).body).exec E.I w with _ | rb₂
      · rw [hbody] at hr; cases hr
      · rw [hbody] at hr
        obtain ⟨out, w₀, hs₀, -, hout, hrel⟩ :=
          hF inh (Guard.at (plan.guard (m.instrument plan)) name id)
          env₁ _ ⟨name, f, b0, (paramStores f (planOf plan name).words b0).map Item.store ++
            (b0.body.map Item.orig ++ (edgeStores f (planOf plan name).words b0).map Item.store),
            hf, hb0, fun it hit => by
              rcases List.mem_append.mp hit with hit | hit
              · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hit
                exact ItemOk.of_store (paramStores_isStore hst)
              · rcases List.mem_append.mp hit with hit | hit
                · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hit
                  exact ItemOk.of_orig hs
                · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hit
                  exact ItemOk.of_store (edgeStores_isStore hst),
            (flatten_blockQ _ _ _ _).symm.trans rfl, hsafe, hpsw, hinh⟩ w rb₂ hbody true
          (SlotOk.stores _ (fun _ _ _ => rfl) (SlotOk.block _ hslA fun st hst hs => hslE st hst hs))
        have hout : ExecSpBody E (ExecSp E) name inh true env₁ b0.body w₀ out := by
          simpa [origs_blockQ] using hout
        have hout : ExecSpBody E (ExecSp E) f.name inh true env₁ b0.body w₀ out := by
          rw [hn]; exact hout
        have hs₀ : SlotHavoc E f.name inh w w₀ := by rw [hn]; exact hs₀
        have hen' : (enter env prev b0).exec E.I w = some (.ok (env₁, w)) := hen
        rcases rb₂ with e | ⟨env₂, w₂⟩
        · simp only [Option.some.injEq] at hr
          subst hr
          rcases hrel with rfl | rfl
          · exact ⟨_, ExecSpBlocks.bodyExit hbl hen' hs₀ hout, Or.inl rfl⟩
          · exact ⟨_, ExecSpBlocks.bodyExit hbl hen' hs₀ hout, Or.inr rfl⟩
        · rcases hrel with rfl | rfl
          swap
          · exact ⟨_, ExecSpBlocks.bodyExit hbl hen' hs₀ hout, Or.inr rfl⟩
          · rcases blockTail_spec _ _ _ hr with ⟨e, ht, rfl⟩ | ⟨vals, ht, rfl⟩ | ⟨dest, ht, hk⟩
            · exact ⟨_, ExecSpBlocks.termExit hbl hen' hs₀ hout (Havoc.refl _ _ _) (fun _ => rfl)
                ht, Or.inl rfl⟩
            · exact ⟨_, ExecSpBlocks.done hbl hen' hs₀ hout (Havoc.refl _ _ _) (fun _ => rfl) ht,
                Or.inl rfl⟩
            · obtain ⟨out', hout', hrel'⟩ :=
                hB inh _ env₂ (some id) dest ⟨name, f, hf, rfl, hinh⟩ w₂ r hk
              exact ⟨out', ExecSpBlocks.goto hbl hen' hs₀ hout (Havoc.refl _ _ _) (fun _ => rfl) ht
                hout', hrel'⟩

end motives

theorem BlocksMotive.congr {plan : SpillPlan} {m : Module} {E : SpEnv}
    {F F' : List Nat → Func → Env → Option Nat → Nat → FeM (List Val)}
    (h : ∀ inh f env prev id, F inh f env prev id = F' inh f env prev id)
    (hF : BlocksMotive (plan := plan) (m := m) (E := E) F) :
    BlocksMotive (plan := plan) (m := m) (E := E) F' := by
  have : F = F' := by funext inh f env prev id; exact h inh f env prev id
  exact this ▸ hF

/-- A run of the instrumented module under its plan's guard that ends is a run of `ExecSp`, or
    `ExecSp` has a run that ends in the panic `spillClobbered`. -/
theorem spilled_run_execSp {plan : SpillPlan} {m : Module} {E : SpEnv} {res fp : RangeTable}
    {slots : SlotTable} (H : BridgeHyp plan m E res slots fp) {inh : List Nat} {name : String}
    {args : List Val}
    (hinh : ∀ x ∈ inh, ∀ q ∈ E.FP name, q.2 ≤ x ∨ x + 32 ≤ q.1) {w : World}
    {r : Except (Exit World) (List Val × World)}
    (hr : (runFuncG (plan.guard (m.instrument plan)) (m.instrument plan) E.c inh name args).exec
      E.I w = some r) :
    ∃ r', ExecSp E inh name args w r' ∧ (r' = r ∨ r' = .error (.panic spillClobbered)) :=
  runFuncG.fixpoint_induct (plan.guard (m.instrument plan)) (m.instrument plan) E.c
    (BodyMotive H) (FuncMotive (E := E)) (BlocksMotive (plan := plan) (m := m) (E := E))
    (body_adm H) func_adm blocks_adm
    (fun F G hF hG => body_step H F G hF hG)
    (fun F3 hB => func_step H F3 hB)
    (fun F F3 hF hB => BlocksMotive.congr (fun inh f env prev id => by
      beta_reduce
      rcases f.block? id with _ | ⟨bid, phis, body, term⟩
      · rfl
      · simp only [bind_assoc]
        congr 1) (blocks_step H F F3 hF hB))
      inh name args hinh w r hr

end Fe.Sonatina
