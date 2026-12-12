import Fe.Sonatina.Stage3.Steps.StoWorld
import Fe.Sonatina.Stage3.Steps.StoInt
import Fe.Sonatina.Stage3.Steps.LsFacts
import Fe.Sonatina.Stage3.Steps.LsCoverSim
import Fe.Sonatina.Stage3.Steps.AliasGenV
import Fe.Sonatina.Stage3.Steps.StoOwner

/-!
# Storage loads forwarded: the proof (`load_store`, E2, E3 and the store variant)

`fwdList stores f f' R` lists the loads of `f` that a storage fact forwards, from the facts `R` claims at each block's entry, each
with the fact's value (a chain through a forwarded store value resolved).  A checker substitutes those values for the loads'
results (`mapFunc L f`): a client of the aliases (`AliasGen.ClientV`).  Along a block a fact holds (`SFact.Holds`): its slot
operand evaluates, and its value operand to the word a load of its kind reads there now.  A load makes one that holds; a store
keeps those of the other kind and those of a slot provably another (`StoWorld.sWord_sStore`); a statement that writes no storage
and runs no code (`quiet`) keeps the world's accounts (a log writes only its logs), and the run's state only extends (`State.Ext`), so a slot's word stays (its value is
valid: `EnvValid`); anything else makes none.  A claim at a block's entry is a fact at the end of each predecessor
(`StoFwd.hintOk`), so it holds there, and after the block's phis, which do not bind its slot or value (`entry_holds`).  At a
forwarded load the fact the scan used holds, so the load gives the fact's value; when that value is itself a forwarded load `y`,
the aliases already hold of `y` (`AliasPoint`), so the load gives `y`'s alias.

A fact a store makes (`stores = true`) holds by `store_holds`: the stored value is of the integer class (`IntEnv`, `StoInt`), and
a load of the slot reads back the word stored, which needs the code owner's account to exist (`Fe.EVM.storeWord` drops the write
otherwise).  The client (`client`) is stated for any `SimInv` whose invariant gives valid environments and whose states advance
by `State.Ext`, given that read-back (`hself`) when stores make facts: that hypothesis is the one place the store variant needs
the code owner's account.  `fwdSim` is the client at `SimInv.eqSubVO` (`StoOwner`), whose invariant has the account, so a
simulation at `Rel.eqSubVO` (`FuncSimVO`), with facts from stores or not.
-/

namespace Fe.Sonatina.Stage3.Place.StoFwd

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.StoWorld
open Fe.Sonatina.Stage3.Place.LsFacts (domAt_le domAt_dst_succ ops_dom evalOp_frame)
open Fe.Sonatina.Stage3.Place.AliasGen
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc)

/-! ## Facts that hold -/

/-- The fact holds: its slot evaluates, and its value to the word a load of its kind at that slot reads. -/
def SFact.Holds (I : ExecutionEnv) (e : HEnv) (st : H.State) (φ : SFact) : Prop :=
  ∃ x, H.evalOp e φ.slot = some x ∧
    H.evalOp e φ.val = some (.int 256 (sWord φ.tr I st.world.accounts (st.uword x)).toNat)

/-- The fact's slot and value are defined above the point before statement `k` of block `b`. -/
def SFact.Scoped (f : HFunc) (b k : Nat) (φ : SFact) : Prop :=
  (∀ x, φ.slot = .var x → DomAt f.skel f.dom b k x) ∧ ∀ x, φ.val = .var x → DomAt f.skel f.dom b k x

def SFactsInv (f : HFunc) (I : ExecutionEnv) (b k : Nat) (e : HEnv) (st : H.State) (F : List SFact) : Prop :=
  ∀ φ ∈ F, φ.Scoped f b k ∧ φ.Holds I e st

/-- The facts the scan has at the point before statement `k` of the block: those claimed at its entry, run through the
    statements before `k`. -/
def factsAt (sv : Operand → Bool) (decls : List (Nat × Ty)) (R : Entry) (blk : HBlock) (k : Nat) : List SFact :=
  (blk.body.take k).foldl (tr sv decls) (EntryHint.get R blk.id)

theorem factsAt_succ {sv : Operand → Bool} {decls : List (Nat × Ty)} {R : Entry} {blk : HBlock} {k : Nat} {s : HStmt}
    (hs : blk.body[k]? = some s) : factsAt sv decls R blk (k + 1) = tr sv decls (factsAt sv decls R blk k) s := by
  unfold factsAt
  rw [List.take_add_one, List.foldl_append]
  simp [hs]

/-- The facts at the end of a block are those of the point after its last statement. -/
theorem exitOf_eq (sv : Operand → Bool) (decls : List (Nat × Ty)) (R : Entry) (blk : HBlock) :
    EntryHint.exitOf (tr sv decls) R blk = factsAt sv decls R blk blk.body.length := by
  simp [EntryHint.exitOf, factsAt]

theorem evalOp_inBlocks {n : Nat} {e : HEnv} (hE : EnvValid n e) {o : Operand} {x : H.Val}
    (h : H.evalOp e o = some x) : x.inBlocks n := by
  cases o with
  | var y => exact (hE y x h).inBlocks
  | imm _ _ =>
    simp only [H.evalOp, Option.some.injEq] at h
    subst h
    trivial

/-- An old fact survives a statement that keeps the words it reads. -/
theorem fact_carry {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some s) {structs : List (String × List Ty)} {I : ExecutionEnv} {e e₁ : HEnv} {st st' : H.State}
    {vals : List H.Val} (hbv : H.bindVals structs e s.dsts vals = some e₁) {φ : SFact} (hS : φ.Scoped f b k)
    (hH : φ.Holds I e st)
    (hw : ∀ x, H.evalOp e φ.slot = some x →
      sWord φ.tr I st'.world.accounts (st'.uword x) = sWord φ.tr I st.world.accounts (st.uword x)) :
    φ.Scoped f b (k + 1) ∧ φ.Holds I e₁ st' := by
  refine ⟨⟨fun x hx => domAt_le (hS.1 x hx), fun x hx => domAt_le (hS.2 x hx)⟩, ?_⟩
  obtain ⟨x, hx, hv⟩ := hH
  refine ⟨x, by rw [evalOp_frame hP hb hs hbv hS.1]; exact hx, ?_⟩
  rw [evalOp_frame hP hb hs hbv hS.2, hw x hx]
  exact hv

/-! ## A quiet statement keeps the accounts -/

theorem evmH_quiet {I : ExecutionEnv} {st : H.State} {op : EvmOp} {args : List Operand} (vs : List H.Val)
    (hq : quiet (.base (.evm op args)) = true) : KeepsAccounts st.world.accounts (H.evmH I st op vs) := by
  by_cases hl : ∃ n, op = .log n
  · obtain ⟨n, rfl⟩ := hl
    exact evmH_log vs
  by_cases hr : AdceH.evmReadOp op = true
  · by_cases har : op.arity.map (·.1) = some vs.length
    · obtain ⟨v, hv⟩ := AdceH.evmH_read (I := I) (st := st) hr har
      rw [hv]
      rfl
    · have hne : (op.arity.map (·.1) != some vs.length) = true := by simpa using har
      unfold H.evmH
      rw [ite_eq_left hne]
      exact trivial
  · refine KeepsWorld.accounts (StoWorld.evmH_keeps vs ?_)
    simp only [quiet, Bool.or_eq_true, beq_iff_eq] at hq
    cases op <;> simp_all [StoDead.memEvm]

theorem quiet_accounts {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val}
    (hq : quiet s.inst = true) (h : HStep c I e st s (.ok vals st')) : st'.world.accounts = st.world.accounts := by
  cases h with
  | ok hi =>
    have hk : KeepsAccounts st.world.accounts (H.stepInst c I e st s.inst) := by
      cases hs : s.inst with
      | base i =>
        cases i with
        | evm op args =>
          rw [hs] at hq
          rw [stepInst_evm]
          cases args.mapM (H.evalOp e) with
          | none => exact trivial
          | some vs =>
            dsimp only
            by_cases hsc : vs.all H.Val.isScalar = true
            · rw [ite_eq_left hsc]
              exact evmH_quiet vs hq
            · rw [ite_eq_right hsc]
              exact trivial
        | _ => exact (stepInst_keeps c I e st fun _ _ h => by cases h).accounts
      | _ => exact (stepInst_keeps c I e st fun _ _ h => by cases h).accounts
    rw [hi] at hk
    exact hk
  | alloca => rfl
  | objAlloc => rfl
  | malloc => rfl

/-! ## The facts along a block -/

/-- The facts after a statement hold.  A fact a store makes (of a value `sv` passes) holds by `hnew` (`store_holds`); with
    facts from loads only there is none. -/
theorem tr_inv {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {sv : Operand → Bool} {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} (hE : EnvValid st.blocks.size e) (hadv : st.Ext st')
    {F : List SFact} (hF : SFactsInv f I b k e st F) (h : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁)
    (hnew : ∀ t a v, storeOf s.inst = some (t, a, v) → sv v = true → SFact.Holds I e₁ st' ⟨t, a, v, true⟩) :
    SFactsInv f I b (k + 1) e₁ st' (tr sv f.decls F s) := by
  have hops := ops_dom hP hb hr hs
  unfold tr
  split
  · -- a store keeps the facts of the other kind and of the slots provably another
    next t a v hsto =>
    have hi := storeOf_some hsto
    obtain ⟨xa, xv, hxa, hxv, -, -, hR⟩ := hstep_store hi h
    cases hperm : I.perm
    · simp only [hperm, Bool.false_eq_true, ite_false] at hR
      cases hR
    · simp only [hperm, ite_true] at hR
      cases hR
      have hkeep : SFactsInv f I b (k + 1) e₁
          { st with world := { st.world with accounts := sStore t I st.world.accounts (st.uword xa) (st.uword xv) } }
          (F.filter fun φ => φ.tr != t || slotNe φ.slot a) := by
        intro φ hφ
        obtain ⟨hφF, hk⟩ := List.mem_filter.mp hφ
        obtain ⟨hS, hH⟩ := hF φ hφF
        refine fact_carry hP hb hs hbv hS hH fun x hx => sWord_sStore fun ⟨ht, hkx⟩ => ?_
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hk
        rcases hk with hk | hk
        · exact hk ht
        · exact slotNe_word hk hx hxa st hkx
      split
      · next hsw =>
        intro φ hφ
        rcases List.mem_cons.mp hφ with rfl | hφ
        · have hdom : ∀ o ∈ [a, v], ∀ z, o = .var z → DomAt f.skel f.dom b k z :=
            fun o ho => hops o (by rw [hi]; simpa [HInst.ops, Inst.args] using ho)
          exact ⟨⟨fun z hz => domAt_le (hdom a (by simp) z hz), fun z hz => domAt_le (hdom v (by simp) z hz)⟩,
            hnew t a v hsto (by simp only [Bool.and_eq_true] at hsw; exact hsw.2)⟩
        · exact hkeep φ hφ
      · exact hkeep
  · next hsto =>
    split
    · -- a load of one result makes its fact
      next t a y τ hlo hd =>
      have hi := loadOf_some hlo
      obtain ⟨x, hx, -, hR⟩ := hstep_load hi h
      cases hR
      have hcarry : SFactsInv f I b (k + 1) e₁ st F := fun φ hφ =>
        fact_carry hP hb hs hbv (hF φ hφ).1 (hF φ hφ).2 fun _ _ => rfl
      split
      · intro φ hφ
        rcases List.mem_cons.mp hφ with rfl | hφ
        · have hadom : ∀ z, a = .var z → DomAt f.skel f.dom b k z :=
            fun z hz => hops a (by rw [hi]; simp [HInst.ops, Inst.args]) z hz
          refine ⟨⟨fun z hz => domAt_le (hadom z hz), fun z hz => ?_⟩, x,
            by rw [evalOp_frame hP hb hs hbv hadom]; exact hx, ?_⟩
          · cases hz
            exact domAt_dst_succ hP hb hs (by rw [hd]; simp)
          · rw [hd] at hbv
            exact LsCover.bindVals_one hbv
        · exact hcarry φ hφ
      · exact hcarry
    · -- a load of another shape keeps them
      next hlo _ =>
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (by rw [hlo]; rfl : (loadOf s.inst).isSome = true)
      obtain ⟨x, -, -, hR⟩ := hstep_load (loadOf_some hp) h
      cases hR
      exact fun φ hφ => fact_carry hP hb hs hbv (hF φ hφ).1 (hF φ hφ).2 fun _ _ => rfl
    · -- anything else keeps them if quiet, and else makes none
      split
      · next hq =>
        have hw := quiet_accounts hq h
        intro φ hφ
        obtain ⟨hS, hH⟩ := hF φ hφ
        refine fact_carry hP hb hs hbv hS hH fun x hx => ?_
        have hu : st'.uword x = st.uword x := by
          simp only [H.State.uword, hadv.word (evalOp_inBlocks hE hx)]
        rw [hw, hu]
      · intro φ hφ
        cases hφ

/-- The fact a store makes holds after it: its value is of the integer class, so an `i256` integer, and a load of its slot then
    reads back the word it stored (`hself`, which needs the code owner's account). -/
theorem store_holds {C : Nat → Bool} {c : H.Ctx} {I : ExecutionEnv} {e e₁ : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} {t : Bool} {a v : Operand} (hI : IntEnv C e) (h : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) (hsto : storeOf s.inst = some (t, a, v)) (hv : storeVal C v = true)
    (hself : ∀ k w, sWord t I (sStore t I st.world.accounts k w) k = w) : SFact.Holds I e₁ st' ⟨t, a, v, true⟩ := by
  obtain ⟨xa, xv, hxa, hxv, -, -, hR⟩ := hstep_store (storeOf_some hsto) h
  cases hperm : I.perm
  · simp only [hperm, Bool.false_eq_true, ite_false] at hR
    cases hR
  · simp only [hperm, ite_true] at hR
    cases hR
    have he₁ : e₁ = e := by
      have := (DefinedH.bindVals_get hbv).1
      unfold H.bindVals at hbv
      split at hbv
      · next hc =>
        simp only [List.length_nil, Bool.and_eq_true, beq_iff_eq, List.length_eq_zero_iff] at hc
        rw [hc.1] at hbv
        simpa using hbv.symm
      · cases hbv
    subst he₁
    obtain ⟨n, rfl, hn⟩ := storeVal_int hI hv hxv
    refine ⟨xa, hxa, ?_⟩
    rw [hxv]
    show some (H.Val.int 256 n) = some (.int 256 (sWord t I (sStore t I st.world.accounts (st.uword xa) (st.uword (.int 256 n)))
      (st.uword xa)).toNat)
    rw [hself]
    show some (H.Val.int 256 n) = some (.int 256 (n % 2 ^ 256))
    rw [Nat.mod_eq_of_lt hn]

/-! ## The scan -/

theorem scanBody_mem {sv : Operand → Bool} {decls : List (Nat × Ty)} {rm : Nat → Bool} :
    ∀ (body : List HStmt) (F : List SFact) {v : Nat} {o : Operand} {src : Bool},
      (v, o, src) ∈ scanBody sv decls rm F body →
      ∃ k s, body[k]? = some s ∧ fwdAt ((body.take k).foldl (tr sv decls) F) s = some (v, o, src)
  | [], F, v, o, src, h => by simp [scanBody] at h
  | s :: ss, F, v, o, src, h => by
    simp only [scanBody, List.mem_append] at h
    rcases h with h | h
    · cases hf : fwdAt F s with
      | none => simp [hf] at h
      | some p =>
        obtain ⟨y, val, b⟩ := p
        simp only [hf] at h
        split at h
        · simp only [List.mem_singleton, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨0, s, rfl, by simpa using hf⟩
        · simp at h
    · obtain ⟨k, s', hs', hf⟩ := scanBody_mem ss _ h
      exact ⟨k + 1, s', by simpa using hs', by simpa [List.take_succ_cons, List.foldl_cons] using hf⟩

/-- An entry of the scan's list is at a load of a block of `f`, with the facts of its point. -/
theorem fwdListB_mem {stores : Bool} {f f' : HFunc} {R : Entry} (hP : hPre f = true) {v : Nat} {o : Operand}
    (h : (v, o) ∈ (fwdListB stores f f' R).map fun p => (p.1, p.2.1)) :
    ∃ b k blk s src, f.block? b = some blk ∧ blk.body[k]? = some s ∧
      fwdAt (factsAt (svOf stores f) f.decls R blk k) s = some (v, o, src) := by
  obtain ⟨⟨v', o', src⟩, hm, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [fwdListB] at hm
  split at hm
  · cases hm
  · change (v', o', src) ∈ fwdListBK stores f f' f.tyMap (intClass f) R at hm
    rw [fwdListBK_eq] at hm
    rename_i hno
    simp only [hno, Bool.false_eq_true, ↓reduceIte, Steps.NatMap.find?_ofList] at hm
    obtain ⟨blk, hbm, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨k, s, hs, hf⟩ := scanBody_mem blk.body _ hm
    exact ⟨blk.id, k, blk, s, src, MemLeg.hblock?_of_mem hP hbm, hs, hf⟩

theorem fwdAt_spec {F : List SFact} {s : HStmt} {v : Nat} {o : Operand} {src : Bool} (h : fwdAt F s = some (v, o, src)) :
    ∃ t a φ, loadOf s.inst = some (t, a) ∧ s.dsts = [(v, .int 256)] ∧ F.find? (·.at t a) = some φ ∧ φ.val = o := by
  unfold fwdAt at h
  split at h
  · next t a y τ hlo hd =>
    split at h
    · next hτ =>
      cases hf : F.find? (·.at t a) with
      | none => simp [hf] at h
      | some φ =>
        simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        have : τ = .int 256 := by simpa using hτ
        subst this
        exact ⟨t, a, φ, hlo, hd, hf, rfl⟩
    · cases h
  · cases h

/-! ## The facts at a block's entry -/

theorem entryOp_spec {f : HFunc} (hP : hPre f = true) {blk : HBlock} {o : Operand}
    (h : entryOp (Steps.defsOf f.skel) f.dom blk o = true) :
    ∀ x, o = .var x → DomAt f.skel f.dom blk.id 0 x ∧ x ∉ blk.phis.map (·.dst) := fun x hx => by
  subst hx
  exact LsFacts.inScopeAt_spec hP h

theorem evalOp_enter {structs : List (String × List Ty)} {e e₁ : HEnv} {prev : Option Nat} {blk : HBlock}
    (he : H.enter structs e prev blk = some e₁) {o : Operand} (ho : ∀ x, o = .var x → x ∉ blk.phis.map (·.dst)) :
    H.evalOp e₁ o = H.evalOp e o := by
  cases o with
  | imm _ _ => rfl
  | var x => exact MemLeg.enter_get he x (ho x rfl)

/-- A fact claimed at a block's entry, holding at the end of a predecessor, holds after the block's phis. -/
theorem entry_holds {f : HFunc} (hP : hPre f = true) {I : ExecutionEnv} {structs : List (String × List Ty)} {e e₁ : HEnv}
    {prev : Option Nat} {blk : HBlock} (he : H.enter structs e prev blk = some e₁) {st : H.State} {φ : SFact}
    (hok : φ.entryOk (Steps.defsOf f.skel) f.dom blk = true) (hH : φ.Holds I e st) :
    φ.Scoped f blk.id 0 ∧ φ.Holds I e₁ st := by
  simp only [SFact.entryOk, Bool.and_eq_true] at hok
  have hs := entryOp_spec hP hok.1
  have hv := entryOp_spec hP hok.2
  obtain ⟨x, hx, hval⟩ := hH
  exact ⟨⟨fun z hz => (hs z hz).1, fun z hz => (hv z hz).1⟩, x,
    by rw [evalOp_enter he fun z hz => (hs z hz).2]; exact hx, by rw [evalOp_enter he fun z hz => (hv z hz).2]; exact hval⟩

/-! ## The checks -/

theorem svOf_spec {stores : Bool} {f : HFunc} {v : Operand} (h : svOf stores f v = true) :
    stores = true ∧ storeVal (classOf stores f) v = true := by
  simpa [svOf, svIn, classOf] using h

theorem hintOk_int {stores : Bool} {f : HFunc} {R : Entry} (h : hintOk stores f R = true) : intOk (classOf stores f) f = true := by
  change hintOkWithK stores f f.tyMap (intClass f) (Steps.defsOf f.skel) (Steps.domTree f.skel) R = true at h
  rw [hintOkWithK_eq] at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem hintOk_claims {stores : Bool} {f : HFunc} {R : Entry} (h : hintOk stores f R = true) :
    EntryHint.hintOk (tr (svOf stores f) f.decls) (SFact.entryOk (Steps.defsOf f.skel) f.dom) f R = true := by
  change hintOkWithK stores f f.tyMap (intClass f) (Steps.defsOf f.skel) (Steps.domTree f.skel) R = true at h
  rw [hintOkWithK_eq] at h
  simp only [DomScope.of, EntryHint.hintOkM_eq, Bool.and_eq_true] at h
  exact h.2

/-- An entry of the resolved list has the value of its key's entry in the list resolved, or that of the variable that value is. -/
theorem resolve_spec {L : List (Nat × Operand)} {v : Nat} {o : Operand} (h : (resolve L).lookup v = some o) :
    ∃ o₀, L.lookup v = some o₀ ∧ (o₀ = o ∨ ∃ y, o₀ = .var y ∧ (resolve L).lookup y = some o) := by
  by_cases hc : chainOk L (L.map fun p => (p.1, chase L L.length p.2)) = true
  · have hr : resolve L = L.map fun p => (p.1, chase L L.length p.2) := by simp only [resolve, hc, ite_true]
    rw [hr] at h ⊢
    have hm := List.all_eq_true.mp hc _ (Steps.mem_of_lookup h)
    simp only at hm
    split at hm
    · next y hy =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hm
      rcases hm with rfl | hm
      · exact ⟨_, hy, .inl rfl⟩
      · exact ⟨_, hy, .inr ⟨y, rfl, hm⟩⟩
    · next o₀ _ hy =>
      simp only [beq_iff_eq] at hm
      exact ⟨o₀, hy, .inl hm.symm⟩
    · cases hm
  · have hr : resolve L = L := by simp [resolve, hc]
    rw [hr] at h
    exact ⟨o, h, .inl rfl⟩

/-! ## The client -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {R : Entry} {L : List (Nat × Operand)} {stores : Bool}

/-- The entries of `L` are located at their loads' definitions, and each is a load the scan forwards, from the facts claimed by
    `R` (and made by stores too if `stores`), to its value or to a variable whose own entry has its value. -/
def FwdWf (stores : Bool) (f : HFunc) (R : Entry) (L : List (Nat × Operand)) : Prop :=
  LocatedDef f L ∧ ∀ v o, L.lookup v = some o → ∃ b k blk s src o₀, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    fwdAt (factsAt (svOf stores f) f.decls R blk k) s = some (v, o₀, src) ∧
      (o₀ = o ∨ ∃ y, o₀ = .var y ∧ L.lookup y = some o)

theorem fwdWf_of {f' : HFunc} (hP : hPre f = true) (hL : LocatedDef f (fwdList stores f f' R)) :
    FwdWf stores f R (fwdList stores f f' R) := by
  refine ⟨hL, fun v o hl => ?_⟩
  obtain ⟨o₀, hl₀, hch⟩ := resolve_spec hl
  obtain ⟨b, k, blk, s, src, hb, hs, hf⟩ := fwdListB_mem hP (Steps.mem_of_lookup hl₀)
  exact ⟨b, k, blk, s, src, o₀, hb, hs, hf, hch⟩

/-- The fact at each point: the values in scope are bound to values of their types, the class's values are integers, and the
    facts the scan has there hold.  At the relation of any
    `SimInv` whose invariant gives a valid environment (`hSE`) and whose states advance by `State.Ext` (`hSA`), given, when
    stores make facts, that a load of a slot reads back the word a store wrote (`hself`). -/
def bodyClient (S : SimInv c I) (hSE : ∀ {e st}, S.V e st → EnvValid st.blocks.size e)
    (hSA : ∀ {st st'}, S.adv st st' → st.Ext st')
    (hself : stores = true → ∀ {e st}, S.V e st → ∀ t k w, sWord t I (sStore t I st.world.accounts k w) k = w)
    (hP : hPre f = true) (hC : intOk (classOf stores f) f = true) (hW : FwdWf stores f R L) : BodyClientV f L c I S where
  P b k e st := PointInv f c.structs b k e ∧ IntEnv (classOf stores f) e ∧
    ∀ blk, f.block? b = some blk → SFactsInv f I b k e st (factsAt (svOf stores f) f.decls R blk k)
  stepOk {b k blk s e e₁ st st' vals} hb hr hs _ hV hK hst hbv _ hadv := by
    obtain ⟨hpi, hI, hF⟩ := hK
    refine ⟨point_succ hP hb hs hpi hbv, intEnv_step hC (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hI
      (stmt_uses hP hb hr hs hpi) hst hbv, fun blk' hb' => ?_⟩
    obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
    rw [factsAt_succ hs]
    refine tr_inv hP hb hr hs (hSE hV) (hSA hadv) (hF blk hb) hst hbv fun t a v hsto hsv => ?_
    obtain ⟨hst', hv⟩ := svOf_spec hsv
    exact store_holds hI hst hbv hsto hv (hself hst' hV t)
  stepCall {b k blk s e e₁ st st' g as vals} hb hr hs _ _ hK hsi hbv _ _ _ := by
    refine ⟨point_succ hP hb hs hK.1 hbv,
      intEnv_call hC (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hsi hK.2.1 hbv, fun blk' hb' => ?_⟩
    obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
    rw [factsAt_succ hs]
    intro φ hφ
    simp [tr, hsi, storeOf, loadOf, quiet, MemAvail.writeFree] at hφ
  hidStep {b k blk s e e₁ st st' vals} hb hr hs hα _ hK hst hbv :=
    completes_of_idx hP hW.1.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨b₀, k₀, blk₀, s₀, src, o₀, hb₀, hs₀, hfwd, hch⟩ := hW.2 v o hl
      obtain ⟨t, a, φ, hlo, hd, hfind, hval⟩ := fwdAt_spec hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb hs (mem_of_idx hj) hb₀ hs₀ (by simp [hd])
      obtain ⟨x, hx, -, hR⟩ := hstep_load (loadOf_some hlo) hst
      cases hR
      have hat := List.find?_some hfind
      simp only [SFact.at, Bool.and_eq_true, beq_iff_eq] at hat
      obtain ⟨ht, ha⟩ := hat
      obtain ⟨⟨-, hSv⟩, x', hx', hv'⟩ := hK.2.2 _ hb φ (List.mem_of_find?_eq_some hfind)
      rw [ha, hx] at hx'
      cases hx'
      rw [hd] at hj
      cases j with
      | zero =>
        refine ⟨_, rfl, ?_⟩
        rcases hch with rfl | ⟨y, rfl, hly⟩
        · rw [← hval, hv', ht]
        · -- the fact's value is a forwarded load `y`, whose alias `o` holds its value
          have hdy := hSv y hval
          obtain ⟨w, hey, heo⟩ := hα y o hly hdy (LocatedDef.target hP hW.1 hly hb hr hdy)
          rw [hval] at hv'
          simp only [H.evalOp, hey] at hv'
          rw [heo, hv', ht]
      | succ j => simp at hj
  hidCall {b k blk s e e₁ st g as vals} hb hr hs _ _ _ hsi hbv :=
    completes_of_idx hP hW.1.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨b₀, k₀, blk₀, s₀, src, o₀, hb₀, hs₀, hfwd, -⟩ := hW.2 v o hl
      obtain ⟨t, a, φ, hlo, hd, -⟩ := fwdAt_spec hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb hs (mem_of_idx hj) hb₀ hs₀ (by simp [hd])
      rw [loadOf_some hlo] at hsi
      cases hsi

/-- `bodyClient` with the facts claimed at each block's entry: they hold at the end of every predecessor, and the class's values
    are integers on entering a block. -/
def client (S : SimInv c I) (hSE : ∀ {e st}, S.V e st → EnvValid st.blocks.size e)
    (hSA : ∀ {st st'}, S.adv st st' → st.Ext st')
    (hself : stores = true → ∀ {e st}, S.V e st → ∀ t k w, sWord t I (sStore t I st.world.accounts k w) k = w)
    (hP : hPre f = true) (hR : hintOk stores f R = true) (hW : FwdWf stores f R L) : ClientV f L c I S where
  toBodyClientV := bodyClient S hSE hSA hself hP (hintOk_int hR) hW
  Pb env st _ b := IntEnv (classOf stores f) env ∧ ∀ blk, f.block? b = some blk → ∀ φ ∈ EntryHint.get R b, φ.Holds I env st
  zero {env env₁ st prev b blk} hb hi _ _ hpb he := by
    refine ⟨point_zero (I := I) hP hi hb (by rw [← enter_eq c I]; exact he),
      intEnv_enter (hintOk_int hR) (List.mem_of_find?_eq_some hb) he hpb.1, fun blk' hb' φ hφ => ?_⟩
    obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
    have hbid : blk.id = b := by simpa using List.find?_some hb
    simp only [factsAt, List.take_zero, List.foldl_nil] at hφ
    have hok := EntryHint.hintOk_ok (hintOk_claims hR) (List.mem_of_find?_eq_some hb) φ hφ
    rw [hbid] at hφ
    have := entry_holds hP he hok (hpb.2 blk hb φ hφ)
    rw [hbid] at this
    exact this
  edge {b blk e st dest} hb hr _ _ hK hterm := by
    refine ⟨hK.2.1, fun dblk hd φ hφ => ?_⟩
    have hdid : dblk.id = dest := by simpa using List.find?_some hd
    have hbid : blk.id = b := by simpa using List.find?_some hb
    have hp : blk ∈ RangeH.predsOf f dblk.id :=
      List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hb, by simpa [hdid] using stepTerm_goto hterm⟩
    have hex := EntryHint.hintOk_pred (hintOk_claims hR) (List.mem_of_find?_eq_some hd) hp (by rw [hbid]; exact hr) φ
      (by rw [hdid]; exact hφ)
    rw [exitOf_eq] at hex
    exact (hK.2.2 blk hb φ hex).2
  init {blk args env st} hhead hbv _ := by
    refine ⟨intEnv_init (hintOk_int hR) hbv, fun dblk _ φ hφ => ?_⟩
    rw [EntryHint.hintOk_entry (hintOk_claims hR) hhead] at hφ
    cases hφ

/-- The aliases `L` of forwarded storage loads, from facts made by loads and, with `stores`, by stores, are a refinement at the
    relation that keeps pointers valid and the code owner's account (`Rel.eqSubVO`): its invariant has the account, so a load
    reads back the word a store wrote (`StoWorld.sWord_sStore_self`). -/
theorem fwdSim (hP : hPre f = true) (hR : hintOk stores f R = true) (hW : FwdWf stores f R L) :
    FuncSimVO c I (mapFunc L f) f :=
  aliasSimVO_gen hP hW.1.located (hW.1.covered hP)
    (client (SimInv.eqSubVO c I) (fun h => h.1.1) id (fun _ _ _ hV t _ _ => StoWorld.sWord_sStore_self t hV.2) hP hR hW)

end sim

end Fe.Sonatina.Stage3.Place.StoFwd
