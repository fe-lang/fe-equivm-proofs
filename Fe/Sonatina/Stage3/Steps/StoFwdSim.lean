import Fe.Sonatina.Stage3.Steps.StoWorld
import Fe.Sonatina.Stage3.Steps.LsFacts
import Fe.Sonatina.Stage3.Steps.LsCoverSim
import Fe.Sonatina.Stage3.Steps.AliasGenV

/-!
# Storage loads forwarded: the proof (`load_store`, E2 and E3)

`fwdList false f f' R` lists the loads of `f` that a storage fact forwards, the facts made by loads only (`StoFwd.tr` with
`stores = false`), from those `R` claims at each block's entry, each with the fact's value.  A checker substitutes those values
for the loads' results (`mapFunc L f`): a client of the aliases (`AliasGen.ClientV` at `SimInv.eqSubV`).  Along a block a fact
holds (`SFact.Holds`): its slot operand evaluates, and its value operand to the word a load of its kind reads there now.  A load
makes one that holds; a store keeps those of the other kind and those of a slot provably another (`StoWorld.sWord_sStore`); a
statement that writes no storage and runs no code (`quiet`) keeps the world, and the run's state only extends (`State.Ext`), so a
slot's word stays (its value is valid: `EnvValid`); anything else makes none.  A claim at a block's entry is a fact at the end of
each predecessor (`StoFwd.hintOk`), so it holds there, and after the block's phis, which do not bind its slot or value
(`entry_holds`).  At a forwarded load the fact the scan used holds, so the load gives the fact's value.

Facts from stores (`stores = true`) are not used: a store to a code owner with no account writes nothing (`Fe.EVM.storeWord`),
so a store's value is not what a load after it reads unless that account exists.  `tr_inv` takes the facts stores make as a
hypothesis (`hnew`), the one place the store variant needs more.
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
def factsAt (stores : Bool) (decls : List (Nat × Ty)) (R : Entry) (blk : HBlock) (k : Nat) : List SFact :=
  (blk.body.take k).foldl (tr stores decls) (EntryHint.get R blk.id)

theorem factsAt_succ {stores : Bool} {decls : List (Nat × Ty)} {R : Entry} {blk : HBlock} {k : Nat} {s : HStmt}
    (hs : blk.body[k]? = some s) : factsAt stores decls R blk (k + 1) = tr stores decls (factsAt stores decls R blk k) s := by
  unfold factsAt
  rw [List.take_add_one, List.foldl_append]
  simp [hs]

/-- The facts at the end of a block are those of the point after its last statement. -/
theorem exitOf_eq (stores : Bool) (decls : List (Nat × Ty)) (R : Entry) (blk : HBlock) :
    EntryHint.exitOf (tr stores decls) R blk = factsAt stores decls R blk blk.body.length := by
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

/-! ## A quiet statement keeps the world -/

theorem evmH_quiet {I : ExecutionEnv} {st : H.State} {op : EvmOp} {args : List Operand} (vs : List H.Val)
    (hq : quiet (.base (.evm op args)) = true) : KeepsWorld st.world (H.evmH I st op vs) := by
  by_cases hr : AdceH.evmReadOp op = true
  · by_cases har : op.arity.map (·.1) = some vs.length
    · obtain ⟨v, hv⟩ := AdceH.evmH_read (I := I) (st := st) hr har
      rw [hv]
      rfl
    · have hne : (op.arity.map (·.1) != some vs.length) = true := by simpa using har
      unfold H.evmH
      rw [ite_eq_left hne]
      exact trivial
  · apply evmH_keeps
    simp only [quiet, Bool.or_eq_true, beq_iff_eq] at hq
    cases op <;> simp_all [StoDead.memEvm]

theorem quiet_world {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val}
    (hq : quiet s.inst = true) (h : HStep c I e st s (.ok vals st')) : st'.world = st.world := by
  cases h with
  | ok hi =>
    have hk : KeepsWorld st.world (H.stepInst c I e st s.inst) := by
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
        | _ => exact stepInst_keeps c I e st fun _ _ h => by cases h
      | _ => exact stepInst_keeps c I e st fun _ _ h => by cases h
    rw [hi] at hk
    exact hk
  | alloca => rfl
  | objAlloc => rfl
  | malloc => rfl

/-! ## The facts along a block -/

/-- The facts after a statement hold.  A fact a store makes (`stores = true`) holds by `hnew`: that is where the world must
    keep a store (the code owner's account exists, `Fe.EVM.storeWord`) and the stored value must be the word a load gives
    back; with `stores = false` there is none. -/
theorem tr_inv {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {stores : Bool} {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} (hE : EnvValid st.blocks.size e) (hadv : st.Ext st')
    {F : List SFact} (hF : SFactsInv f I b k e st F) (h : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁)
    (hnew : stores = true → ∀ t a v, storeOf s.inst = some (t, a, v) → SFact.Holds I e₁ st' ⟨t, a, v, true⟩) :
    SFactsInv f I b (k + 1) e₁ st' (tr stores f.decls F s) := by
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
            hnew (by simp only [Bool.and_eq_true] at hsw; exact hsw.1.1) t a v hsto⟩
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
        have hw := quiet_world hq h
        intro φ hφ
        obtain ⟨hS, hH⟩ := hF φ hφ
        refine fact_carry hP hb hs hbv hS hH fun x hx => ?_
        have hu : st'.uword x = st.uword x := by
          simp only [H.State.uword, hadv.word (evalOp_inBlocks hE hx)]
        rw [hw, hu]
      · intro φ hφ
        cases hφ

/-! ## The scan -/

theorem scanBody_mem {stores : Bool} {decls : List (Nat × Ty)} {rm : Nat → Bool} :
    ∀ (body : List HStmt) (F : List SFact) {v : Nat} {o : Operand} {src : Bool},
      (v, o, src) ∈ scanBody stores decls rm F body →
      ∃ k s, body[k]? = some s ∧ fwdAt ((body.take k).foldl (tr stores decls) F) s = some (v, o, src)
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

/-- An entry of `fwdList` is at a load of a block of `f`, with the facts of its point. -/
theorem fwdList_mem {stores : Bool} {f f' : HFunc} {R : Entry} (hP : hPre f = true) {v : Nat} {o : Operand}
    (h : (v, o) ∈ fwdList stores f f' R) :
    ∃ b k blk s src, f.block? b = some blk ∧ blk.body[k]? = some s ∧
      fwdAt (factsAt stores f.decls R blk k) s = some (v, o, src) := by
  unfold fwdList at h
  obtain ⟨⟨v', o', src⟩, hm, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [fwdListB] at hm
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

/-! ## The client -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {R : Entry} {L : List (Nat × Operand)}

/-- The entries of `L` are located at their loads' definitions, and each is a load the scan forwards to its value, from the
    facts made by loads and claimed by `R`. -/
def FwdWf (f : HFunc) (R : Entry) (L : List (Nat × Operand)) : Prop :=
  LocatedDef f L ∧ ∀ v o, L.lookup v = some o → ∃ b k blk s src, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    fwdAt (factsAt false f.decls R blk k) s = some (v, o, src)

theorem fwdWf_of {f' : HFunc} (hP : hPre f = true) (hL : LocatedDef f (fwdList false f f' R)) :
    FwdWf f R (fwdList false f f' R) :=
  ⟨hL, fun _ _ hl => fwdList_mem hP (Steps.mem_of_lookup hl)⟩

def bodyClient (hP : hPre f = true) (hW : FwdWf f R L) : BodyClientV f L c I (SimInv.eqSubV c I) where
  P b k e st := ∀ blk, f.block? b = some blk → SFactsInv f I b k e st (factsAt false f.decls R blk k)
  stepOk {b k blk s e e₁ st st' vals} hb hr hs _ hV hK hst hbv _ hadv blk' hb' := by
    obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
    rw [factsAt_succ hs]
    exact tr_inv hP hb hr hs hV.1 hadv (hK blk hb) hst hbv fun h => by cases h
  stepCall {b k blk s e e₁ st st' g as vals} hb hr hs _ _ _ hsi hbv _ _ blk' hb' := by
    obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
    rw [factsAt_succ hs]
    intro φ hφ
    simp [tr, hsi, storeOf, loadOf, quiet, MemAvail.writeFree] at hφ
  hidStep {b k blk s e e₁ st st' vals} hb hr hs _ _ hK hst hbv :=
    completes_of_idx hP hW.1.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨b₀, k₀, blk₀, s₀, src, hb₀, hs₀, hfwd⟩ := hW.2 v o hl
      obtain ⟨t, a, φ, hlo, hd, hfind, hval⟩ := fwdAt_spec hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb hs (mem_of_idx hj) hb₀ hs₀ (by simp [hd])
      obtain ⟨x, hx, -, hR⟩ := hstep_load (loadOf_some hlo) hst
      cases hR
      have hat := List.find?_some hfind
      simp only [SFact.at, Bool.and_eq_true, beq_iff_eq] at hat
      obtain ⟨ht, ha⟩ := hat
      obtain ⟨-, x', hx', hv'⟩ := hK _ hb φ (List.mem_of_find?_eq_some hfind)
      rw [ha, hx] at hx'
      cases hx'
      rw [hd] at hj
      cases j with
      | zero => exact ⟨_, rfl, by rw [← hval, hv', ht]⟩
      | succ j => simp at hj
  hidCall {b k blk s e e₁ st g as vals} hb hr hs _ _ _ hsi hbv :=
    completes_of_idx hP hW.1.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨b₀, k₀, blk₀, s₀, src, hb₀, hs₀, hfwd⟩ := hW.2 v o hl
      obtain ⟨t, a, φ, hlo, hd, -⟩ := fwdAt_spec hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb hs (mem_of_idx hj) hb₀ hs₀ (by simp [hd])
      rw [loadOf_some hlo] at hsi
      cases hsi

def client (hP : hPre f = true) (hR : hintOk false f R = true) (hW : FwdWf f R L) :
    ClientV f L c I (SimInv.eqSubV c I) where
  toBodyClientV := bodyClient hP hW
  Pb env st _ b := ∀ blk, f.block? b = some blk → ∀ φ ∈ EntryHint.get R b, φ.Holds I env st
  zero {env env₁ st prev b blk} hb _ _ _ hpb he blk' hb' φ hφ := by
    obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
    have hbid : blk.id = b := by simpa using List.find?_some hb
    simp only [factsAt, List.take_zero, List.foldl_nil] at hφ
    have hok := EntryHint.hintOk_ok hR (List.mem_of_find?_eq_some hb) φ hφ
    rw [hbid] at hφ
    have := entry_holds hP he hok (hpb blk hb φ hφ)
    rw [hbid] at this
    exact this
  edge {b blk e st dest} hb hr _ _ hK hterm dblk hd φ hφ := by
    have hdid : dblk.id = dest := by simpa using List.find?_some hd
    have hbid : blk.id = b := by simpa using List.find?_some hb
    have hp : blk ∈ RangeH.predsOf f dblk.id :=
      List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hb, by simpa [hdid] using stepTerm_goto hterm⟩
    have hex := EntryHint.hintOk_pred hR (List.mem_of_find?_eq_some hd) hp (by rw [hbid]; exact hr) φ
      (by rw [hdid]; exact hφ)
    rw [exitOf_eq] at hex
    exact (hK blk hb φ hex).2
  init {blk args env st} hhead _ _ dblk _ φ hφ := by
    rw [EntryHint.hintOk_entry hR hhead] at hφ
    cases hφ

/-- The aliases `L` of forwarded storage loads are a refinement at the relation that carries pointer validity. -/
theorem fwdSim (hP : hPre f = true) (hR : hintOk false f R = true) (hW : FwdWf f R L) : FuncSimV c I (mapFunc L f) f :=
  aliasSimV_gen hP hW.1.located (hW.1.covered hP) (client hP hR hW)

end sim

end Fe.Sonatina.Stage3.Place.StoFwd
