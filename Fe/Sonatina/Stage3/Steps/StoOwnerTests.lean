import Fe.Sonatina.Stage3.Steps.StoOwner

/-!
# Store-to-load forwarding at `Rel.eqSubVO`: the smallest example

`f₁` is `evm_sstore 0 1; v0 = evm_sload 0; evm_return_word v0`; `f₂`, its forwarded version, is `evm_sstore 0 1;
evm_return_word 1`, the load dropped.  `fwd` relates them at `eqSubVO` by hand: from a state that has the code owner's account,
the store keeps it and the load reads the stored word (`StoWorld.sWord_sStore_self`), so both return the word 1 (`run₁`,
`run₂`); where the call may not write, both exit `static` at the store.  The section lemma `secRefinesQH_of_funcSimVO` then
concludes `H.SecRefinesQ` (`sec_refines`).

They are not related at `eqSubV`, whose states need not have the account.  Take `I.perm = true`, a world whose account map has
no account at `I.codeOwner` (`∅`), no calls, the world `0` and the state `State.init w`, which `eqSubV` relates to itself.  The
store is dropped (`storeWord` leaves the map as it is), so the output returns `wordBytes 1`; the input's load reads 0
(`load_reads_zero`) and it returns `wordBytes 0`.  `eqSubV` relates halts by equality and excuses only `ub` and `exhausted`, so
`FuncSimV c I f₂ f₁` fails there, and `H.SecRefines (sec f₁) (sec f₂)` fails at that world.
-/

namespace Fe.Sonatina.Stage3.Place.StoOwnerTests

open Ethereum Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.StoWorld

/-- `evm_sstore 0 1`. -/
def store : HStmt := { dsts := [], inst := .base (.evm .sstore [.imm 256 0, .imm 256 1]) }

/-- `v0 = evm_sload 0`. -/
def load : HStmt := { dsts := [(0, .int 256)], inst := .base (.evm .sload [.imm 256 0]) }

/-- One block: `body`, then `evm_return_word w`. -/
def blk (body : List HStmt) (w : Operand) : HBlock := { id := 0, phis := [], body, term := .returnWord w }

def fn (body : List HStmt) (w : Operand) : HFunc := { name := "f", params := [], rets := [], blocks := [blk body w] }

/-- The input: the load reads the slot just stored. -/
def f₁ : HFunc := fn [store, load] (.var 0)

/-- The forwarded output: the stored word for the load. -/
def f₂ : HFunc := fn [store] (.imm 256 1)

def sec (f : HFunc) : HSection := ⟨⟨[], [f], some 0, []⟩, "f", []⟩

/-- The state after `evm_sstore 0 1`. -/
def stored (I : ExecutionEnv) (st : H.State) : H.State :=
  { st with world := { st.world with
      accounts := sStore false I st.world.accounts (st.uword (.int 256 0)) (st.uword (.int 256 1)) } }

/-- How both functions end from a state that has the code owner's account. -/
def outcome (I : ExecutionEnv) (st : H.State) : Outcome :=
  if I.perm then .ends (.error (.stop (wordBytes 1) (stored I st).world)) else .ends (.error .static)

theorem store_inst (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) :
    stepInst c I env st store.inst = if I.perm then .ok [] (stored I st) else .exit .static :=
  evmH_store I st false (.int 256 0) (.int 256 1)

theorem load_inst (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) :
    stepInst c I env st load.inst = .ok [.int 256 (sWord false I st.world.accounts (st.uword (.int 256 0))).toNat] st :=
  evmH_load I st false (.int 256 0)

/-- The output's body: the store goes on to `stored` where the call may write, and exits `static` where it may not. -/
theorem body₂ {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {env : (HLang c I).Env} {st : (HLang c I).St}
    {b : (HLang c I).BO} (h : ExecBodyO (HLang c I) C env [store] st b) :
    b = if I.perm then .cont env (stored I st) else .halt (.ends (.error .static)) := by
  generalize hl : [store] = l at h
  cases h with
  | nil => cases hl
  | step hs hb hr =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    cases hr
    obtain ⟨x, y, hx, hy, -, -, hR⟩ := hstep_store (t := false) rfl hs
    cases hx
    cases hy
    cases hp : I.perm <;> simp only [hp, ite_true, ite_false, Bool.false_eq_true] at hR ⊢
    · cases hR
    · cases hR
      cases hb
      rfl
  | halt hs =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    obtain ⟨x, y, hx, hy, -, -, hR⟩ := hstep_store (t := false) rfl hs
    cases hx
    cases hy
    cases hp : I.perm <;> simp only [hp, ite_true, ite_false, Bool.false_eq_true] at hR ⊢
    · cases hR
      rfl
    · cases hR
  | call hs =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    cases hs
  | callHalt hs =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    cases hs

/-- The output's runs. -/
theorem run₂ {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {st : H.State} {o : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C f₂ ({}, none, 0, st) o) : o = .halt (outcome I st) := by
  rcases h with ⟨h, -⟩ | ⟨h⟩
  · cases h with
    | goto hb _ _ ht =>
      cases hb
      cases ht
  · cases h with
    | ret hb _ _ ht =>
      cases hb
      cases ht
    | halt hb hen hbody ht =>
      cases hb
      cases hen
      have := body₂ hbody
      cases hp : I.perm <;> simp only [hp, ite_true, ite_false, Bool.false_eq_true] at this
      · cases this
      · cases this
        cases ht
        simp only [outcome, hp, ite_true]
        rfl
    | bodyHalt hb hen hbody =>
      cases hb
      cases hen
      have := body₂ hbody
      cases hp : I.perm <;> simp only [hp, ite_true, ite_false, Bool.false_eq_true] at this
      · cases this
        simp only [outcome, hp, ite_false, Bool.false_eq_true]
      · cases this

/-- The input's run from a state that has the code owner's account. -/
theorem run₁ {c : H.Ctx} {I : ExecutionEnv} (C : CallRel (HLang c I)) {st : H.State}
    (ho : OwnerExists st.world.accounts I) :
    ExecBlocksO (HLang c I) C f₁ ({}, none, 0, st) (.halt (outcome I st)) := by
  have h₁ := store_inst c I {} st
  cases hp : I.perm <;> simp only [hp, ite_true, ite_false, Bool.false_eq_true] at h₁ <;>
    simp only [outcome, hp, ite_true, ite_false, Bool.false_eq_true]
  · exact .done (.bodyHalt rfl rfl (.halt (.exit h₁)))
  · have h₂ := load_inst c I ({} : HEnv) (stored I st)
    rw [show (stored I st).world.accounts = sStore false I st.world.accounts _ _ from rfl,
      show (stored I st).uword (.int 256 0) = st.uword (.int 256 0) from rfl, sWord_sStore_self false ho] at h₂
    exact .done (.halt rfl rfl (.step (.ok h₁) rfl (.step (.ok h₂) rfl .nil)) rfl)

/-- The forwarding is a simulation at `eqSubVO`. -/
theorem fwd (c : H.Ctx) (I : ExecutionEnv) : FuncSimVO c I f₂ f₁ := by
  intro C _ _ C' _ ρ args' args st' st o' ha hs ⟨e, env, he, hp, hr⟩
  obtain ⟨⟨rfl, -, -⟩, ho⟩ := hs
  cases ha with
  | cons => cases hp
  | nil =>
    cases he
    cases hp
    rw [run₂ hr]
    exact ⟨_, ⟨blk [store, load] (.var 0), {}, rfl, rfl, run₁ C ho⟩, .inr rfl⟩

/-- End to end: the forwarded section refines the input on every world that has the code owner's account. -/
theorem sec_refines (Q : ExecutionEnv → Prop) : H.SecRefinesQ Q (sec f₁) (sec f₂) := by
  refine secRefinesQH_of_funcSimVO rfl rfl rfl rfl fun g f' hg => ?_
  have hg' : g = "f" ∧ f' = f₂ := by
    simp [sec, HModule.func?, f₂, fn] at hg
    exact ⟨hg.1.symm, hg.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hg'
  exact ⟨f₁, by simp [sec, HModule.func?, f₁, fn], fun I _ => fwd _ I⟩

/-- `SimInv.eqSubVO` gives what `StoFwdSim.client` asks of its invariant: a load reads back the word a store of its kind wrote
    (`hself`, the store variant), a valid environment (`hSE`), and states that advance by `State.Ext` (`hSA`). -/
theorem client_args (c : H.Ctx) (I : ExecutionEnv) (stores : Bool) :
    (stores = true → ∀ {e st}, (AliasGen.SimInv.eqSubVO c I).V e st → ∀ t k w,
      sWord t I (sStore t I st.world.accounts k w) k = w) ∧
    (∀ {e st}, (AliasGen.SimInv.eqSubVO c I).V e st → EnvValid st.blocks.size e) ∧
    (∀ {st st'}, (AliasGen.SimInv.eqSubVO c I).adv st st' → st.Ext st') :=
  ⟨fun _ _ _ hV t _ _ => sWord_sStore_self t hV.2, fun h => h.1.1, id⟩

/-- Without the code owner's account the store is dropped and the load reads 0. -/
theorem load_reads_zero (I : ExecutionEnv) {σ : AccountMap} (h : σ.get? I.codeOwner = none) (k v : UInt256) :
    sWord false I (sStore false I σ k v) k = ⟨0⟩ := by
  rw [Std.ExtTreeMap.get?_eq_getElem?] at h
  simp [sWord, sStore, slotWord, storeWord, h, Option.option, Std.ExtTreeMap.get?_eq_getElem?]

end Fe.Sonatina.Stage3.Place.StoOwnerTests
