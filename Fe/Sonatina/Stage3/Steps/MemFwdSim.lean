import Fe.Sonatina.Stage3.Steps.MemFwd
import Fe.Sonatina.Stage3.Steps.StoFwdSim
import Fe.Sonatina.Cfg.MemAvailRead

/-!
# Memory loads merged with an earlier load of the same address: the proof (`load_store`, N0)

`fwdList f f' R` lists the loads of `f` that a memory fact forwards, from the facts `R` claims at each block's entry, each with the
result of the load that made the fact.  A checker substitutes those results for the loads' (`mapFunc L f`): a client of the
aliases (`AliasGen.ClientV`) at `Rel.eqSubV`.  Along a block a fact holds (`MFact.Holds`): its type is a value type, and a load
of that type at its address, run now, gives its value's value and keeps the state.  A load makes one that holds (it gave that
value, and keeps the state); a statement that keeps the blocks of the state (`keep`: `MemAvail.stepInst_blocks`, and a load)
keeps every fact, as a load at a value type reads only the blocks (`stepInst_mload_blocks`) and the environment only at its
address (`stepInst_mload_env`); anything else makes none.  A claim at a block's entry is a fact at the end of each predecessor
(`hintOk`), so it holds there, and after the block's phis, which bind neither its address nor its value (`entry_holds`).  At a
forwarded load the fact holds, so the load, the same instruction in the same state, gives the fact's value.
-/

namespace Fe.Sonatina.Stage3.Place.MemFwd

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.LsFacts (domAt_le domAt_dst_succ ops_dom evalOp_frame)
open Fe.Sonatina.Stage3.Place.AliasGen
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc)

/-! ## A load at a value type -/

/-- A load reads the environment only at its address. -/
theorem stepInst_mload_env {c : H.Ctx} {I : ExecutionEnv} {e e₁ : HEnv} {st : H.State} {a : Operand} {ty : Ty}
    (h : H.evalOp e₁ a = H.evalOp e a) :
    H.stepInst c I e₁ st (.base (.mload a ty)) = H.stepInst c I e st (.base (.mload a ty)) := by
  simp only [H.stepInst, h]

/-- A load at a value type that gives a value and keeps the state gives it in a state with the same blocks. -/
theorem stepInst_mload_blocks {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st₁ st₂ : H.State} {a : Operand} {ty : Ty}
    {v : H.Val} (hv : Ty.value ty = true) (hb : st₂.blocks = st₁.blocks)
    (h : H.stepInst c I e st₁ (.base (.mload a ty)) = .ok [v] st₁) :
    H.stepInst c I e st₂ (.base (.mload a ty)) = .ok [v] st₂ := by
  have hr : ∀ x n, st₂.range x n = st₁.range x n := fun x n => by simp only [H.State.range, hb]
  have ha : st₂.addrOf = st₁.addrOf := funext fun b => by simp only [H.State.addrOf, hb]
  have hc : ∀ b o n, st₂.cellsAt b o n = st₁.cellsAt b o n := fun b o n => by simp only [H.State.cellsAt, hb]
  have hl : ∀ b o t, st₂.load b o t = st₁.load b o t := fun b o t => by simp only [H.State.load, hc, ha]
  unfold H.stepInst at h ⊢
  simp only at h ⊢
  cases hx : H.evalOp e a with
  | none => simp [hx] at h
  | some x =>
    cases hsx : x.isScalar
    · simp [hx, hsx] at h
    · cases hrg : st₁.range x 32 with
      | none => simp [hx, hsx, hv, hrg] at h
      | some r =>
        cases r with
        | empty => simp [hx, hsx, hv, hrg] at h
        | «at» b o =>
          cases hld : st₁.load b o ty with
          | none => simp [hx, hsx, hv, hrg, hld] at h
          | some w =>
            simp [hx, hsx, hv, hrg, hld] at h
            subst h
            simp [hsx, hv, hr, hl, hrg, hld]

/-! ## Facts that hold -/

/-- The fact holds: its type is a value type, and a load of it at its address, run now, gives the value of `val` and keeps the
    state. -/
def MFact.Holds (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (φ : MFact) : Prop :=
  Ty.value φ.ty = true ∧ ∃ v, H.evalOp e (.var φ.val) = some v ∧ H.stepInst c I e st (.base (.mload φ.addr φ.ty)) = .ok [v] st

/-- The fact's address and value are defined above the point before statement `k` of block `b`. -/
def MFact.Scoped (f : HFunc) (b k : Nat) (φ : MFact) : Prop :=
  (∀ x, φ.addr = .var x → DomAt f.skel f.dom b k x) ∧ DomAt f.skel f.dom b k φ.val

def MFactsInv (f : HFunc) (c : H.Ctx) (I : ExecutionEnv) (b k : Nat) (e : HEnv) (st : H.State) (F : List MFact) : Prop :=
  ∀ φ ∈ F, φ.Scoped f b k ∧ φ.Holds c I e st

/-- The facts the scan has at the point before statement `k` of the block: those claimed at its entry, run through the
    statements before `k`. -/
def factsAt (R : Entry) (blk : HBlock) (k : Nat) : List MFact := (blk.body.take k).foldl tr (EntryHint.get R blk.id)

theorem factsAt_succ {R : Entry} {blk : HBlock} {k : Nat} {s : HStmt} (hs : blk.body[k]? = some s) :
    factsAt R blk (k + 1) = tr (factsAt R blk k) s := by
  unfold factsAt
  rw [List.take_add_one, List.foldl_append]
  simp [hs]

theorem exitOf_eq (R : Entry) (blk : HBlock) : EntryHint.exitOf tr R blk = factsAt R blk blk.body.length := by
  simp [EntryHint.exitOf, factsAt]

theorem var_dom {f : HFunc} {b k y : Nat} (h : DomAt f.skel f.dom b k y) : ∀ x, Operand.var y = .var x → DomAt f.skel f.dom b k x :=
  fun x hx => by
    cases hx
    exact h

/-- A fact survives a statement that keeps the blocks. -/
theorem fact_carry {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some s) {c : H.Ctx} {I : ExecutionEnv} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val}
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) (hbl : st'.blocks = st.blocks) {φ : MFact} (hS : φ.Scoped f b k)
    (hH : φ.Holds c I e st) : φ.Scoped f b (k + 1) ∧ φ.Holds c I e₁ st' := by
  refine ⟨⟨fun x hx => domAt_le (hS.1 x hx), domAt_le hS.2⟩, ?_⟩
  obtain ⟨hty, v, hval, hld⟩ := hH
  refine ⟨hty, v, ?_, ?_⟩
  · rw [evalOp_frame hP hb hs hbv (var_dom hS.2)]
    exact hval
  · rw [stepInst_mload_env (evalOp_frame hP hb hs hbv hS.1)]
    exact stepInst_mload_blocks hty hbl hld

theorem keep_cases {i : HInst} (h : keep i = true) : (∃ a ty, i = .base (.mload a ty)) ∨ MemAvail.writeFree i = true := by
  unfold keep at h
  split at h
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr h

/-- A statement `keep` admits keeps the blocks. -/
theorem keep_blocks {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val}
    (hk : keep s.inst = true) (h : HStep c I e st s (.ok vals st')) : st'.blocks = st.blocks := by
  cases h with
  | ok hi =>
    rcases keep_cases hk with ⟨a, ty, hsi⟩ | hw
    · rw [hsi] at hi
      obtain ⟨_, _, _, _, rfl, -⟩ := MemAvail.stepInst_mload_ok hi
      rfl
    · have := MemAvail.stepInst_blocks c I e st hw
      rw [hi] at this
      exact this
  | alloca hs' => rw [hs'] at hk; simp [keep, MemAvail.writeFree] at hk
  | objAlloc hs' => rw [hs'] at hk; simp [keep, MemAvail.writeFree] at hk
  | malloc hs' => rw [hs'] at hk; simp [keep, MemAvail.writeFree] at hk

/-- A load's step: it gives one value and keeps the state. -/
theorem hstep_mload {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val} {a : Operand}
    {ty : Ty} (hsi : s.inst = .base (.mload a ty)) (h : HStep c I e st s (.ok vals st')) :
    H.stepInst c I e st (.base (.mload a ty)) = .ok vals st' := by
  cases h with
  | ok hi => rw [hsi] at hi; exact hi
  | alloca hs' => rw [hs'] at hsi; cases hsi
  | objAlloc hs' => rw [hs'] at hsi; cases hsi
  | malloc hs' => rw [hs'] at hsi; cases hsi

/-! ## The facts along a block -/

/-- The facts after a statement hold. -/
theorem tr_inv {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e e₁ : HEnv}
    {st st' : H.State} {vals : List H.Val} {F : List MFact} (hF : MFactsInv f c I b k e st F)
    (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    MFactsInv f c I b (k + 1) e₁ st' (tr F s) := by
  unfold tr
  split
  · -- a load of one result keeps the state, and makes its fact
    next a ty y τ hsi hd =>
    have hi := hstep_mload hsi h
    obtain ⟨x, v, n, hx, rfl, rfl, -⟩ := MemAvail.stepInst_mload_ok hi
    have hcarry : MFactsInv f c I b (k + 1) e₁ st' F := fun φ hφ =>
      fact_carry hP hb hs hbv rfl (hF φ hφ).1 (hF φ hφ).2
    split
    · next hc =>
      intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hφ
      · have hadom : ∀ z, a = .var z → DomAt f.skel f.dom b k z :=
          fun z hz => ops_dom hP hb hr hs a (by rw [hsi]; simp [HInst.ops, Inst.args]) z hz
        simp only [Bool.and_eq_true] at hc
        refine ⟨⟨fun z hz => domAt_le (hadom z hz), domAt_dst_succ hP hb hs (by rw [hd]; simp)⟩, hc.1, v, ?_, ?_⟩
        · rw [hd] at hbv
          exact LsCover.bindVals_one hbv
        · rw [stepInst_mload_env (evalOp_frame hP hb hs hbv hadom)]
          exact hi
      · exact hcarry φ hφ
    · exact hcarry
  · -- anything else keeps them if it keeps the blocks, and else makes none
    split
    · next hk =>
      exact fun φ hφ => fact_carry hP hb hs hbv (keep_blocks hk h) (hF φ hφ).1 (hF φ hφ).2
    · intro φ hφ
      cases hφ

/-! ## The scan -/

theorem scanBody_mem {rm : Nat → Bool} :
    ∀ (body : List HStmt) (F : List MFact) {v w : Nat}, (v, w) ∈ scanBody rm F body →
      ∃ k s, body[k]? = some s ∧ fwdAt ((body.take k).foldl tr F) s = some (v, w)
  | [], F, v, w, h => by simp [scanBody] at h
  | s :: ss, F, v, w, h => by
    simp only [scanBody, List.mem_append] at h
    rcases h with h | h
    · cases hf : fwdAt F s with
      | none => simp [hf] at h
      | some p =>
        obtain ⟨y, val⟩ := p
        simp only [hf] at h
        split at h
        · simp only [List.mem_singleton, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨0, s, rfl, by simpa using hf⟩
        · simp at h
    · obtain ⟨k, s', hs', hf⟩ := scanBody_mem ss _ h
      exact ⟨k + 1, s', by simpa using hs', by simpa [List.take_succ_cons, List.foldl_cons] using hf⟩

theorem fwdAt_spec {F : List MFact} {s : HStmt} {v w : Nat} (h : fwdAt F s = some (v, w)) :
    ∃ a ty τ φ, s.inst = .base (.mload a ty) ∧ s.dsts = [(v, τ)] ∧ F.find? (·.at a ty) = some φ ∧ φ.val = w := by
  unfold fwdAt at h
  split at h
  · next a ty y τ hsi hd =>
    cases hf : F.find? (·.at a ty) with
    | none => simp [hf] at h
    | some φ =>
      simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨a, ty, τ, φ, hsi, hd, hf, rfl⟩
  · cases h

/-! ## The facts at a block's entry -/

/-- A fact claimed at a block's entry, holding at the end of a predecessor, holds after the block's phis. -/
theorem entry_holds {f : HFunc} (hP : hPre f = true) {c : H.Ctx} {I : ExecutionEnv} {e e₁ : HEnv} {prev : Option Nat}
    {blk : HBlock} (he : H.enter c.structs e prev blk = some e₁) {st : H.State} {φ : MFact}
    (hok : φ.entryOk (Steps.defsOf f.skel) f.dom blk = true) (hH : φ.Holds c I e st) :
    φ.Scoped f blk.id 0 ∧ φ.Holds c I e₁ st := by
  simp only [MFact.entryOk, Bool.and_eq_true] at hok
  have ha := StoFwd.entryOp_spec hP hok.1
  have hv := LsFacts.inScopeAt_spec hP hok.2
  obtain ⟨hty, w, hw, hld⟩ := hH
  refine ⟨⟨fun z hz => (ha z hz).1, hv.1⟩, hty, w, ?_, ?_⟩
  · rw [StoFwd.evalOp_enter he fun z hz => by cases hz; exact hv.2]
    exact hw
  · rw [stepInst_mload_env (StoFwd.evalOp_enter he fun z hz => (ha z hz).2)]
    exact hld

/-! ## The client -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {R : Entry} {L : List (Nat × Operand)}

/-- The entries of `L` are located at their loads' definitions, and each is a load the scan forwards, from the facts claimed by
    `R`, to the result of the load that made the fact. -/
def FwdWf (f : HFunc) (R : Entry) (L : List (Nat × Operand)) : Prop :=
  LocatedDef f L ∧ ∀ v o, L.lookup v = some o → ∃ b k blk s w, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    fwdAt (factsAt R blk k) s = some (v, w) ∧ o = .var w

theorem fwdWf_of {f' : HFunc} (hP : hPre f = true) (hL : LocatedDef f (fwdList f f' R)) : FwdWf f R (fwdList f f' R) := by
  refine ⟨hL, fun v o hl => ?_⟩
  have hmL := Steps.mem_of_lookup hl
  simp only [fwdList] at hmL
  split at hmL
  · cases hmL
  · simp only [Steps.NatMap.find?_ofList] at hmL
    obtain ⟨blk, hbm, hmB⟩ := List.mem_flatMap.mp hmL
    obtain ⟨⟨v', w⟩, hmS, he⟩ := List.mem_map.mp hmB
    obtain ⟨k, s, hs, hf⟩ := scanBody_mem blk.body _ hmS
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨blk.id, k, blk, s, w, MemLeg.hblock?_of_mem hP hbm, hs, hf, rfl⟩

/-- The facts the scan has at each point hold. -/
def bodyClient (hP : hPre f = true) (hW : FwdWf f R L) : BodyClientV f L c I (SimInv.eqSubV c I) where
  P b k e st := ∀ blk, f.block? b = some blk → MFactsInv f c I b k e st (factsAt R blk k)
  stepOk {b k blk s e e₁ st st' vals} hb hr hs _ _ hK hst hbv _ _ := fun blk' hb' => by
    obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
    rw [factsAt_succ hs]
    exact tr_inv hP hb hr hs (hK blk hb) hst hbv
  stepCall {b k blk s e e₁ st st' g as vals} hb _ hs _ _ _ hsi _ _ _ _ := fun blk' hb' => by
    obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
    rw [factsAt_succ hs]
    intro φ hφ
    simp [tr, hsi, keep, MemAvail.writeFree] at hφ
  hidStep {b k blk s e e₁ st st' vals} hb hr hs _ _ hK hst hbv :=
    completes_of_idx hP hW.1.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨b₀, k₀, blk₀, s₀, w, hb₀, hs₀, hfwd, rfl⟩ := hW.2 v o hl
      obtain ⟨a, ty, τ, φ, hsi, hd, hfind, hval⟩ := fwdAt_spec hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb hs (mem_of_idx hj) hb₀ hs₀ (by simp [hd])
      have hat := List.find?_some hfind
      simp only [MFact.at, Bool.and_eq_true, beq_iff_eq] at hat
      obtain ⟨ha, ht⟩ := hat
      obtain ⟨-, -, u, hu, hld⟩ := hK _ hb φ (List.mem_of_find?_eq_some hfind)
      rw [ha, ht] at hld
      have hi := hstep_mload hsi hst
      rw [hld] at hi
      cases hi
      rw [hd] at hj
      cases j with
      | zero => exact ⟨u, rfl, by rw [← hval]; exact hu⟩
      | succ j => simp at hj
  hidCall {b k blk s e e₁ st g as vals} hb hr hs _ _ _ hsi hbv :=
    completes_of_idx hP hW.1.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨b₀, k₀, blk₀, s₀, w, hb₀, hs₀, hfwd, -⟩ := hW.2 v o hl
      obtain ⟨a, ty, τ, φ, hsi', hd, -⟩ := fwdAt_spec hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb hs (mem_of_idx hj) hb₀ hs₀ (by simp [hd])
      rw [hsi'] at hsi
      cases hsi

/-- `bodyClient` with the facts claimed at each block's entry: they hold at the end of every predecessor. -/
def client (hP : hPre f = true) (hR : hintOk f R = true) (hW : FwdWf f R L) : ClientV f L c I (SimInv.eqSubV c I) where
  toBodyClientV := bodyClient hP hW
  Pb env st _ b := ∀ blk, f.block? b = some blk → ∀ φ ∈ EntryHint.get R b, φ.Holds c I env st
  zero {env env₁ st prev b blk} hb _ _ _ hpb he := fun blk' hb' φ hφ => by
    obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
    have hbid : blk.id = b := by simpa using List.find?_some hb
    simp only [factsAt, List.take_zero, List.foldl_nil] at hφ
    have hok := EntryHint.hintOk_ok (hintOk_eq .. ▸ hR) (List.mem_of_find?_eq_some hb) φ hφ
    rw [hbid] at hφ
    have := entry_holds hP he hok (hpb blk hb φ hφ)
    rw [hbid] at this
    exact this
  edge {b blk e st dest} hb hr _ _ hK hterm := fun dblk hd φ hφ => by
    have hdid : dblk.id = dest := by simpa using List.find?_some hd
    have hbid : blk.id = b := by simpa using List.find?_some hb
    have hp : blk ∈ RangeH.predsOf f dblk.id :=
      List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hb, by simpa [hdid] using stepTerm_goto hterm⟩
    have hex := EntryHint.hintOk_pred (hintOk_eq .. ▸ hR) (List.mem_of_find?_eq_some hd) hp (by rw [hbid]; exact hr) φ
      (by rw [hdid]; exact hφ)
    rw [exitOf_eq] at hex
    exact (hK blk hb φ hex).2
  init {blk args env st} hhead _ _ := fun dblk _ φ hφ => by
    rw [EntryHint.hintOk_entry (hintOk_eq .. ▸ hR) hhead] at hφ
    cases hφ

/-- The aliases `L` of memory loads merged with an earlier load of the same address are a refinement at `Rel.eqSubV`. -/
theorem fwdSim (hP : hPre f = true) (hR : hintOk f R = true) (hW : FwdWf f R L) : FuncSimV c I (mapFunc L f) f :=
  aliasSimV_gen hP hW.1.located (hW.1.covered hP) (client hP hR hW)

end sim

end Fe.Sonatina.Stage3.Place.MemFwd
