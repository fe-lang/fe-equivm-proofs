import Fe.Sonatina.Link2.Call
import Fe.Sonatina.Link2.Blocks
import Fe.Sonatina.Link2.MappingSlotBody
import Fe.Sonatina.Link2.EventsBody
import Fe.Sonatina.Link2.EventsLog
import Fe.Sonatina.Link2.SendValue
import Fe.Sonatina.Link2.RevertError
import Fe.Sonatina.Link2.DynStringLoad
import Fe.Sonatina.Link2.DynStringStore
import Fe.Sonatina.Link2.DynStringReturn
import Fe.Sonatina.Link2.BytesByteAt
import Fe.Sonatina.Link2.BytesDecode

/-!
# The library functions the checker recognizes whole

Some functions of Fe's standard library build raw memory, which the statement checker has no rule for.  A recognizer
accepts each of them by its whole body.  This file is the one place where the function simulation (`Link2/FuncSim.lean`)
meets them:

- `libFuncOk`: the recognizers together (`mapping_slot`, `Event::emit`, `send_value`, `revert_error`), the part of
  `checkFnB` beside `shapeOfB` (`checkFnB_cases`, `Link2/FuncCheck.lean`);
- `libFuncOk_body`: an accepted function has a body; `libFunc_sound`: its runs are simulated (`FuncPost`);
- `assertMsg_run`: the same for the one recognizer of a block, the revert of an `assert!` with a message
  (`assertMsgBlockOk`, which `mkChain` accepts as a chain of its own).

To retire a family, remove its recognizer from `checkFnB` and `libFuncOk`, and its case from the two theorems.

`HaltsAs` and `FuncPost` are what the simulation of a run gives: they are stated here, below every file that uses them.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection stepInst stepTerm bindVals evalOp IRes TRes
  ExecBody ExecBlocks ExecFunc BOut FOut)

/-! ## What the simulation of a run gives -/

/-- The spec's run from the machine `m` matches the halt `out`: steps, then an exit `out` matches. -/
def HaltsAs (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (m : Machine) (s : InterpState)
    (w : World) (out : Fe.Sonatina.H.Outcome) : Prop :=
  ∃ e, (∃ m' s' w', Steps P host I m s w m' s' w' ∧ StepExits P host I m' s' w' e) ∧ OutMatches out e

theorem HaltsAs.after {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {m m₁ : Machine}
    {s s₁ : InterpState} {w w₁ : World} {out : Fe.Sonatina.H.Outcome} (h : HaltsAs P host I m₁ s₁ w₁ out)
    (hst : Steps P host I m s w m₁ s₁ w₁) : HaltsAs P host I m s w out := by
  obtain ⟨e, ⟨m', s', w', hst', hx⟩, hm⟩ := h
  exact ⟨e, ⟨m', s', w', hst.trans hst', hx⟩, hm⟩

/-- What the run of a U function to the outcome `o` gives the spec's call of the body `fid` on `args`, from the cells
    `s` and the world `w` that the ghost world `G` relates: a return, by the call's return of a related value, at most
    `budgetOf B r.symbol` heap bytes spent; a halt, under quiet caller frames, by an exit it matches. -/
def FuncPost (B : Budgets) (P : Program) (regionLen : Nat) (creations : List (String × ByteArray)) (I : ExecutionEnv)
    (r : FnRec) (fid : FuncId) (args : Array Value) (effects : Array (Nat × Ref)) (rest : List Frame) (G : W)
    (s : InterpState) (w : World) (o : FOut) : Prop :=
  (∀ vals hs', o = .ret vals hs' → ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
      CellsKeep s.cells.size s s' G G' ∧
      ReturnsTo P (specHost regionLen creations) I fid args effects rest s w v s' w' ∧
      ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
  (∀ out, o = .halt out → QuietB rest → ∃ e, ExitsWith P (specHost regionLen creations) I fid args effects rest s w e ∧
      OutMatches out e)

/-! ## The recognizers -/

/-- The plan `r` is that of a library function some recognizer accepts whole. -/
def libFuncOk (P : Program) (U : HModule) (B : Budgets) (r : FnRec) : Bool :=
  mappingSlotOk P U B r || eventEmitRecOk P U B r || SendValue.sendValueOk P U B r ||
    RevertError.revertErrorOk P U B r || DynString.dynStringStoreRecOk B P U r ||
    DynString.dynStringLoadRecOk B P U r || DynString.returnValueDynRecOk B P U r ||
    BytesByteAt.bytesByteAtRecOk P U r || BytesDecode.bytesDecodeRecOk B P U r

theorem libFuncOk_cases {P : Program} {U : HModule} {B : Budgets} {r : FnRec} (h : libFuncOk P U B r = true) :
    mappingSlotOk P U B r = true ∨ eventEmitRecOk P U B r = true ∨ SendValue.sendValueOk P U B r = true ∨
      RevertError.revertErrorOk P U B r = true ∨ DynString.dynStringStoreRecOk B P U r = true ∨
      DynString.dynStringLoadRecOk B P U r = true ∨ DynString.returnValueDynRecOk B P U r = true ∨
      BytesByteAt.bytesByteAtRecOk P U r = true ∨ BytesDecode.bytesDecodeRecOk B P U r = true := by
  simpa only [libFuncOk, Bool.or_eq_true, or_assoc] using h

theorem mappingSlotOk_body {P : Program} {U : HModule} {B : Budgets} {r : FnRec} (h : mappingSlotOk P U B r = true) :
    ∃ f func owner proj dimpl res body,
      r.func? = some f ∧ P.funcs[f]? = some func ∧ func.kind = .body owner proj dimpl res body := by
  unfold mappingSlotOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨-, hmatch⟩ := h
  split at hmatch
  · rename_i keyCls fid nparams unw hpar horig
    unfold nBodyOf at hmatch
    cases hfn : P.funcs[fid]? with
    | none => simp [hfn] at hmatch
    | some func =>
      rw [hfn] at hmatch
      cases hfk : func.kind with
      | intrinsic _ _ _ _ => simp [hfk] at hmatch
      | body owner proj dimpl res body =>
        exact ⟨fid, func, owner, proj, dimpl, res, body, by simp [FnRec.func?, horig], hfn, hfk⟩
  · cases hmatch

/-- A library function accepted whole has a body of `P`. -/
theorem libFuncOk_body {P : Program} {U : HModule} {B : Budgets} {r : FnRec} (h : libFuncOk P U B r = true) :
    ∃ f func owner proj dimpl res body,
      r.func? = some f ∧ P.funcs[f]? = some func ∧ func.kind = .body owner proj dimpl res body := by
  rcases libFuncOk_cases h with h | h | h | h | h | h | h | h | h
  · exact mappingSlotOk_body h
  · exact eventEmitRecOk_body h
  · exact SendValue.sendValueOk_body h
  · exact RevertError.revertErrorOk_body h
  · exact DynString.dynStringStoreRecOk_body h
  · exact DynString.dynStringLoadRecOk_body h
  · exact DynString.returnValueDynRecOk_body h
  · exact BytesByteAt.bytesByteAtRecOk_body h
  · exact BytesDecode.bytesDecodeRecOk_body h

/-! ## Their budgets -/

theorem mappingSlotOk_budget {P : Program} {U : HModule} {B : Budgets} {r : FnRec}
    (h : mappingSlotOk P U B r = true) : 64 ≤ budgetOf B r.symbol := by
  unfold mappingSlotOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1

theorem eventEmitRecOk_budget {P : Program} {U : HModule} {B : Budgets} {r : FnRec}
    (h : eventEmitRecOk P U B r = true) : 32 ≤ budgetOf B r.symbol := by
  unfold eventEmitRecOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.1.1

theorem sendValueOk_budget {P : Program} {U : HModule} {B : Budgets} {r : FnRec}
    (h : SendValue.sendValueOk P U B r = true) : 32 ≤ budgetOf B r.symbol := by
  unfold SendValue.sendValueOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

theorem revertErrorOk_budget {P : Program} {U : HModule} {B : Budgets} {r : FnRec}
    (h : RevertError.revertErrorOk P U B r = true) : 0 < budgetOf B r.symbol := by
  unfold RevertError.revertErrorOk at h
  split at h
  · dsimp only at h
    split at h
    · next harity _ _ =>
      split at harity
      · split at harity
        · omega
        · cases harity
      · split at harity
        · next hc =>
          have := (Bool.and_eq_true _ _).mp hc
          have := of_decide_eq_true this.2
          omega
        · cases harity
      · cases harity
    · cases h
  · cases h

theorem budgets_isEmpty_of_pos {B : Budgets} {g : String} (h : 0 < budgetOf B g) : !B.isEmpty = true := by
  cases B with
  | nil => simp [budgetOf] at h
  | cons _ _ => rfl

theorem FnRec.func?_origin {r : FnRec} {fid : FuncId} (h : r.func? = some fid) :
    ∃ nparams unw, r.origin = .body fid nparams unw := by
  cases ho : r.origin with
  | body fid' nparams unw => simp [FnRec.func?, ho] at h; subst h; exact ⟨nparams, unw, rfl⟩
  | synthetic _ | heap _ _ _ => simp [FnRec.func?, ho] at h

theorem FnRec.isHeap_of_func? {r : FnRec} {fid : FuncId} (h : r.func? = some fid) : r.isHeap = false := by
  obtain ⟨_, _, ho⟩ := FnRec.func?_origin h
  simp [FnRec.isHeap, ho]

/-! ## Their soundness -/

/-- **The dispatch**: every run of a library function accepted whole is simulated by its body. -/
theorem libFunc_sound {B : Budgets} {P : Program} {S : HSection} {r : FnRec} {fid : FuncId} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {vs : List Fe.Sonatina.H.Val}
    {hs : Fe.Sonatina.H.State} {o : FOut} {G : W} {s : InterpState} {w : World} {args : Array Value}
    {effects : Array (Nat × Ref)} {rest : List Frame}
    (hok : libFuncOk P S.module B r = true) (hfid : r.func? = some fid)
    (hbd : budgetOf B r.symbol > 0 → G.req0 + G.spent + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget)
    (ha : ArgsRelB G s r args effects vs) (hec : !B.isEmpty = true → ErasedCapsRel P r args) (hrel : StRel G s w hs)
    (hrun : ExecFunc S I r.symbol vs hs o) :
    FuncPost B P regionLen creations I r fid args effects rest G s w o := by
  obtain ⟨nparams, unw, horig⟩ := FnRec.func?_origin hfid
  rcases libFuncOk_cases hok with hms | hev | hsv | hre | hds | hdl | hdr | hba | hdec
  · have hpos : 0 < budgetOf B r.symbol := Nat.lt_of_lt_of_le (by decide) (mappingSlotOk_budget hms)
    have h := mappingSlot_sound (regionLen := regionLen) (creations := creations) (rest := rest) hms horig (hbd hpos)
      ha hrel hrun
    exact ⟨h.1, fun out heq _ => (h.2 out heq).elim⟩
  · have hpos : 0 < budgetOf B r.symbol := Nat.lt_of_lt_of_le (by decide) (eventEmitRecOk_budget hev)
    have h := eventEmit_sound (regionLen := regionLen) (creations := creations) (rest := rest) hev horig (hbd hpos)
      ha (hec (budgets_isEmpty_of_pos hpos)) hrel hrun
    exact ⟨h.1, fun out heq _ => h.2 out heq⟩
  · have hpos : 0 < budgetOf B r.symbol := Nat.lt_of_lt_of_le (by decide) (sendValueOk_budget hsv)
    have h := SendValue.sendValue_sound (regionLen := regionLen) (creations := creations) (rest := rest) hsv horig
      (hbd hpos) ha (hec (budgets_isEmpty_of_pos hpos)) hrel hrun
    exact ⟨h.1, fun out heq _ => h.2 out heq⟩
  · have h := RevertError.revertError_sound (regionLen := regionLen) (creations := creations) (rest := rest) hre horig
      (hbd (revertErrorOk_budget hre)) ha hrel hrun
    exact ⟨h.1, fun out heq _ => h.2 out heq⟩
  · exact DynString.dynStringStoreRec_sound hds hfid regionLen creations I hrun hbd ha hrel
  · exact DynString.dynStringLoadRec_sound hdl hfid hbd ha hrel hrun
  · exact DynString.returnValueDynRec_sound hdr hfid hbd ha hec hrel hrun
  · exact BytesByteAt.bytesByteAtRec_sound hba hfid ha hrel hrun
  · exact BytesDecode.bytesDecodeRec_sound hdec hfid hbd ha hrel hrun

/-- The one recognizer of a block: U's revert block of an `assert!` with a message runs to its end, its terminator
    halts, and the spec's `fail` at the N block's end exits with the same data. -/
theorem assertMsg_run {P : Program} {host : Fe.Host.Host Env World} {S : HSection} {I : ExecutionEnv} {msg : String}
    {bU : HBlock} {allocLen : Nat} {env : HEnv} {hs : Fe.Sonatina.H.State} {o : BOut} {blkN : Block} {G : W}
    {s : InterpState} {w : World} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {a : Abs} {rest : List Frame}
    (hok : assertMsgBlockOk msg bU = some allocLen)
    (hbud : hs.heapReq + Fe.Sonatina.H.align32 allocLen < Fe.Sonatina.H.heapBudget)
    (hstmts : blkN.statements = #[]) (hterm : blkN.terminator = .fail (.assert (some msg)))
    (hb : b.blocks[fr.block]? = some blkN) (hst : fr.stmt = 0) (hinv : Inv G s base P b r fr env a)
    (hbody : ExecBody S I env bU.body hs o) :
    ∃ env₂ hs₂ out, o = .cont env₂ hs₂ ∧ stepTerm I env₂ hs₂ bU.term = .halt out ∧
      HaltsAs P host I ⟨fr :: rest⟩ s w out := by
  obtain ⟨hno, hcont⟩ := assertMsgBlock_sound (S := S) (I := I) (env := env) hok hbud
  cases o with
  | halt out => exact (hno out hbody).elim
  | cont env₂ hs₂ =>
    have hat : AtTerm fr blkN := ⟨hinv.body ▸ hinv.flags, hinv.body ▸ hb, by simp [hst, hstmts], hinv.work⟩
    exact ⟨env₂, hs₂, _, rfl, hcont env₂ hs₂ _ hbody rfl, .revert (Fe.Sem.assertData msg),
      ⟨⟨fr :: rest⟩, s, w, .refl _ _ _, stepExits_assertMsg P host I hat hterm⟩,
      .revert (Fe.Sem.assertData msg), rfl, .revert _⟩

end Fe.Link2
