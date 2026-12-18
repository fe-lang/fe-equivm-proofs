import Fe.Sonatina.Link2.Checker

/-!
# The run of a block's statements (`funcSim`'s first motive)

`BodyMotive` says what `ExecBody`'s run of a block's instructions gives the spec, from a statement boundary or from
inside a statement (`BodyHead`).  The cases of the induction (`Link2/FuncSim.lean`) are the theorems of the last
section, `BodyMotive.nil`, `inst`, `instHalt`, `call` and `callHalt`; below them:

- the statement kinds' soundness, by the number of U instructions the statement's range has (`stmt0_sound`,
  `stmt1_sound`, `stmt1_call`, `stmt2_cases`): templates, operations, slots, objects, calls.  A new kind of
  `stmtNonWalkOk` is a new case of these;
- `segs0_run`, the statements no instruction carries, and `BodyPost`, the result of a run of statements;
- the rules of a step and what follows it (`BodyMotive.afterStmt`, `afterWalk`, `afterSplit1`, `goOn`), and
  `body_split_cont` and `body_split_halt`, which take each place an instruction may stand at to its rule.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection stepInst stepTerm bindVals evalOp IRes TRes
  ExecBody ExecBlocks ExecFunc BOut FOut)

/-! ## The statement kinds' soundness -/

section Stmt

variable {P : Program} {fns : List FnRec} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame}
  {env : HEnv} {a a' : Abs} {blk : Block} {st : Statement} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}

/-- Classification of a non-empty statement segment accepted by `stmtOkB`. -/
theorem stmtOkB_nonempty {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {zeroRet : List String}
    {i : HStmt} {tail : List HStmt}
    (hok : stmtOkB B P fns b r a st (i :: tail) structs zeroRet = some a') :
    (tail = [] ∧ stmtNonWalkOk B P fns b r a st [i] structs zeroRet = some a') ∨
    (∃ i2, tail = [i2] ∧ stmtNonWalkOk B P fns b r a st [i, i2] structs zeroRet = some a') ∨
    statePathOk B (budgetOf B r.symbol) P fns b r a st (i :: tail) = some a' ∨
    DynString.dynStringLitStmtOk B (budgetOf B r.symbol) structs P b r a st (i :: tail) = some a' := by
  unfold stmtOkB at hok
  cases hnw : stmtNonWalkOk B P fns b r a st (i :: tail) structs zeroRet with
  | none =>
    rw [hnw] at hok
    cases hsp : statePathOk B (budgetOf B r.symbol) P fns b r a st (i :: tail) with
    | some a₁ => rw [hsp] at hok; cases hok; exact .inr (.inr (.inl rfl))
    | none => rw [hsp] at hok; exact .inr (.inr (.inr hok))
  | some a₁ =>
    rw [hnw] at hok; cases hok
    cases tail with
    | nil => exact .inl ⟨rfl, hnw⟩
    | cons i2 rest =>
      cases rest with
      | nil => exact .inr (.inl ⟨i2, rfl, hnw⟩)
      | cons i3 rest' => simp [stmtNonWalkOk] at hnw

/-- A statement no U instruction carries: `Sim`. -/
theorem stmt0_sound {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {zeroRet : List String}
    {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} (hok : stmtOkB B P fns b r a st [] structs zeroRet = some a')
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st) (hrel : StRel G s w hs) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 (.cont env hs) := by
  have hsp : statePathOk B (budgetOf B r.symbol) P fns b r a st [] = none := by simp [statePathOk]
  have hdl : DynString.dynStringLitStmtOk B (budgetOf B r.symbol) structs P b r a st [] = none := by
    unfold DynString.dynStringLitStmtOk
    split; · rfl
    cases st.kind <;> try rfl
    next v rhs =>
      cases rhs <;> try rfl
      next c =>
        cases c <;> try rfl
        next cv =>
          cases cv <;> try rfl
          next ty hex =>
            dsimp only
            split <;> try rfl
            split <;> rfl
  unfold stmtOkB at hok
  cases hnw : stmtNonWalkOk B P fns b r a st [] structs zeroRet with
  | none => rw [hnw, hsp, hdl] at hok; cases hok
  | some a₁ =>
    rw [hnw] at hok; cases hok
    simp only [stmtNonWalkOk] at hnw
    split at hnw
    · next a₂ ht => cases hnw; exact tmpl0_sound ht hinv hat hrel
    · rw [opOk_nil] at hnw
      have hcn : callOkBZ zeroRet B (budgetOf B r.symbol) P fns b r a st [] (!B.isEmpty) = none := rfl
      rw [hcn] at hnw
      dsimp only at hnw
      split at hnw
      · next a₂ hs0 => cases hnw; exact slot0_sound hs0 hinv hat hrel
      · split at hnw
        · next a₂ ho0 => cases hnw; exact obj0_sound ho0 hinv hat hrel
        · simp only [List.isEmpty_nil, ↓reduceIte] at hnw
          exact DynString.dynStringDrop_sound hnw hinv hat hrel

/-- A non-walk statement one U instruction carries, other than a call: `Sim` of the instruction's run. -/
theorem stmt1_sound {B : Budgets} {zeroRet : List String} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {S : HSection} {i : HStmt} {o : BOut}
    (hok : stmtNonWalkOk B P fns b r a st [i] S.module.structs zeroRet = some a')
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 o := by
  simp only [stmtNonWalkOk] at hok
  split at hok
  · next a₁ ht => cases hok; exact tmpl1_sound ht hinv hat hrel hrun
  · split at hok
    · next a₁ ho => cases hok; exact op1_sound ho hinv hat hrel hrun
    · split at hok
      · next a₁ hc =>
        obtain ⟨g, ops, hinst⟩ := callOkBZ_inst hc
        exact absurd hinst (hrun.noCall g ops)
      · split at hok
        · next a₁ hs1 => cases hok; exact slot1_sound hs1 hinv hat hrel hrun
        · split at hok
          · next a₁ ho1 => cases hok; exact obj1_sound ho1 hinv hat hrel hrun
          · simp at hok

/-- A non-walk statement one U instruction carries, a call: C1's (`callOkB`). -/
theorem stmt1_call {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {zeroRet : List String}
    {i : HStmt} {g : String} {ops : List Fe.Sonatina.Operand}
    (hok : stmtNonWalkOk B P fns b r a st [i] structs zeroRet = some a')
    (hsi : i.inst = .base (.call g ops)) :
    callOkBZ zeroRet B (budgetOf B r.symbol) P fns b r a st [i] (!B.isEmpty) = some a' := by
  simp only [stmtNonWalkOk] at hok
  split at hok
  · next a₁ ht => exact absurd hsi (tmpl1_noCall ht g ops)
  · split at hok
    · next a₁ ho => exact absurd hsi (op1_noCall ho g ops)
    · split at hok
      · next a₁ hc => cases hok; exact hc
      · split at hok
        · next a₁ hs1 => exact absurd hsi (slot1_noCall hs1 g ops)
        · split at hok
          · next a₁ ho1 => exact absurd hsi (obj1_noCall ho1 g ops)
          · simp at hok

/-- A non-walk statement two U instructions carry: `opOk`'s, `slotOk`'s, or `objOk`'s. -/
theorem stmt2_cases {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {zeroRet : List String}
    {i1 i2 : HStmt} (hok : stmtNonWalkOk B P fns b r a st [i1, i2] structs zeroRet = some a') :
    opOk P b r a st [i1, i2] = some a' ∨
      (opOk P b r a st [i1, i2] = none ∧ slotOk P b r a st [i1, i2] = some a') ∨
      (opOk P b r a st [i1, i2] = none ∧ slotOk P b r a st [i1, i2] = none ∧
        objOk structs P b r a st [i1, i2] = some a') := by
  have htmpl : tmplOk P b r a st [i1, i2] = none := by
    unfold tmplOk
    split <;> try rfl
    · simp [loadOk]
    · simp [storeOk]
    · simp [envOk]
  have hcall : callOkBZ zeroRet B (budgetOf B r.symbol) P fns b r a st [i1, i2] (!B.isEmpty) = none := by
    simp [callOkBZ, callOkB]
  simp only [stmtNonWalkOk] at hok
  rw [htmpl] at hok
  dsimp only at hok
  split at hok
  · next a₁ ho => cases hok; exact .inl ho
  · next hno =>
    rw [hcall] at hok
    dsimp only at hok
    split at hok
    · next a₁ hslot => cases hok; exact .inr (.inl ⟨hno, hslot⟩)
    · next hns =>
      split at hok
      · next a₁ hobj => cases hok; exact .inr (.inr ⟨hno, hns, hobj⟩)
      · simp at hok

theorem stmt2_i1_pure {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {zeroRet : List String}
    {i1 i2 : HStmt} (hok : stmtNonWalkOk B P fns b r a st [i1, i2] structs zeroRet = some a') :
    ((∃ z1 cop ox oy, i1 = ⟨[(z1, .int 1)], .base (.cmp cop ox oy)⟩) ∨
      (∃ u k, i1 = ⟨[], .enumAssertVariant (.var u) k⟩)) ∨
      (∃ u1 ty1 a1 a2, i1 = ⟨[(u1, ty1)], .base (.bin .add a1 a2)⟩) ∨
      (∃ p pty baseTy op k, i1 = ⟨[(p, pty)], .objProj baseTy op [.imm 256 k]⟩) := by
  rcases stmt2_cases hok with ho | ⟨-, hs⟩ | ⟨-, -, hobj⟩
  · exact .inl (op2_isCmp ho)
  · exact .inr (.inl (slot2_i1_add hs))
  · exact .inr (.inr (obj2_i1_proj hobj))

theorem stmt2_step1 {B : Budgets} {zeroRet : List String} {S : HSection} {I : ExecutionEnv} {i1 i2 : HStmt}
    {hs hs' : Fe.Sonatina.H.State} {env env' : HEnv} {vals : List Fe.Sonatina.H.Val}
    (hok : stmtNonWalkOk B P fns b r a st [i1, i2] S.module.structs zeroRet = some a') (hinv : Inv G s base P b r fr env a)
    (hrel : StRel G s w hs)
    (hstep : stepInst S.ctx I env hs i1.inst = .ok vals hs')
    (hbv : bindVals S.module.structs env i1.dsts vals = some env') :
    hs' = hs ∧
      ((∃ h2 : HeadOp2, h2.inst = i2 ∧ h2.st = st ∧ h2.preExit = a ∧ h2.postExit = a' ∧
          h2.Valid P b r fr env' ∧ Inv G s base P b r fr env' h2.midAbs) ∨
        (∃ s2 : HeadSlot2, s2.inst = i2 ∧ s2.st = st ∧ s2.preExit = a ∧ s2.postExit = a' ∧
          s2.Valid P b r fr env' ∧ Inv G s base P b r fr env' s2.midAbs) ∨
        (∃ o2 : HeadObj2, o2.inst = i2 ∧ o2.st = st ∧ o2.preExit = a ∧ o2.postExit = a' ∧
          o2.Valid S.module.structs P b r G s fr env' ∧ Inv G s base P b r fr env' o2.midAbs)) := by
  rcases stmt2_cases hok with ho | ⟨-, hslot⟩ | ⟨-, -, hobj⟩
  · obtain ⟨rfl, h2⟩ := op2_step1 ho hinv hstep hbv
    exact ⟨rfl, .inl h2⟩
  · obtain ⟨rfl, s2⟩ := slot2_step1 hslot hinv hstep hbv
    exact ⟨rfl, .inr (.inl s2)⟩
  · obtain ⟨rfl, o2⟩ := obj2_step1 hobj hinv hrel hstep hbv
    exact ⟨rfl, .inr (.inr o2)⟩

theorem stmt2_noHalt {B : Budgets} {zeroRet : List String} {S : HSection} {I : ExecutionEnv} {i1 i2 : HStmt}
    {hs : Fe.Sonatina.H.State} {out : Fe.Sonatina.H.Outcome}
    (hok : stmtNonWalkOk B P fns b r a st [i1, i2] S.module.structs zeroRet = some a')
    (hinv : Inv G s base P b r fr env a) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i1 (.halt out)) : False := by
  rcases stmt2_cases hok with ho | ⟨-, hslot⟩ | ⟨-, -, hobj⟩
  · exact op2_noHalt ho hinv hrun
  · exact slot2_noHalt hslot hinv hrun
  · exact obj2_noHalt hobj hinv hrel hrun

/-- A run of an instruction that allocates nothing, when it goes on, is a step of the evaluator. -/
theorem InstRun.cont_step {S : HSection} {I : ExecutionEnv} {i : HStmt} {env env' : HEnv}
    {hs hs' : Fe.Sonatina.H.State} (h : InstRun S I env hs i (.cont env' hs'))
    (hno : (∀ ty, i.inst ≠ .base (.alloca ty)) ∧ (∀ ty, i.inst ≠ .objAlloc ty) ∧ ∀ op, i.inst ≠ .base (.malloc op)) :
    ∃ vals, stepInst S.ctx I env hs i.inst = .ok vals hs' ∧
      bindVals S.module.structs env i.dsts vals = some env' := by
  cases h with
  | step hi hb => exact ⟨_, hi, hb⟩
  | alloca hi => exact absurd hi (hno.1 _)
  | objAlloc hi => exact absurd hi (hno.2.1 _)
  | malloc hi => exact absurd hi (hno.2.2 _)

/-- The first of a statement's two U instructions goes on: to the state between the two (`stmt2_step1`). -/
theorem stmt2_cont {B : Budgets} {zeroRet : List String} {S : HSection} {I : ExecutionEnv} {i1 i2 : HStmt}
    {hs hs' : Fe.Sonatina.H.State} {env env' : HEnv}
    (hok : stmtNonWalkOk B P fns b r a st [i1, i2] S.module.structs zeroRet = some a') (hinv : Inv G s base P b r fr env a)
    (hrel : StRel G s w hs) (hrun : InstRun S I env hs i1 (.cont env' hs')) :
    hs' = hs ∧
      ((∃ h2 : HeadOp2, h2.inst = i2 ∧ h2.st = st ∧ h2.preExit = a ∧ h2.postExit = a' ∧
          h2.Valid P b r fr env' ∧ Inv G s base P b r fr env' h2.midAbs) ∨
        (∃ s2 : HeadSlot2, s2.inst = i2 ∧ s2.st = st ∧ s2.preExit = a ∧ s2.postExit = a' ∧
          s2.Valid P b r fr env' ∧ Inv G s base P b r fr env' s2.midAbs) ∨
        (∃ o2 : HeadObj2, o2.inst = i2 ∧ o2.st = st ∧ o2.preExit = a ∧ o2.postExit = a' ∧
          o2.Valid S.module.structs P b r G s fr env' ∧ Inv G s base P b r fr env' o2.midAbs)) := by
  obtain ⟨vals, hi, hbv⟩ := hrun.cont_step (by
    rcases stmt2_i1_pure hok with (⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
      exact ⟨nofun, nofun, nofun⟩)
  exact stmt2_step1 hok hinv hrel hi hbv

theorem stmt2_noCall {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {zeroRet : List String}
    {i1 i2 : HStmt} {g : String} {ops : List Fe.Sonatina.Operand}
    (hok : stmtNonWalkOk B P fns b r a st [i1, i2] structs zeroRet = some a') :
    i1.inst ≠ .base (.call g ops) := by
  rcases stmt2_i1_pure hok with (⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> nofun

/-- The first of a two-instruction index check's instructions goes on: to the state between the two. -/
theorem splitCheckIndex2_cont {S : HSection} {I : ExecutionEnv} {env env' : HEnv} {hs hs' : Fe.Sonatina.H.State}
    {stg : SplitStage} {i2 : HStmt} (hok : SplitStageOk P b r stg) (hi2 : stg.tailInst2? = some i2)
    (hinv : Inv G s base P b r fr env stg.preExit) (hrun : InstRun S I env hs stg.tailInst (.cont env' hs')) :
    hs' = hs ∧ ∃ sp2 : HeadSplit2, sp2.stg = stg ∧ sp2.inst = i2 ∧ sp2.Valid P b r fr env' ∧
      Inv G s base P b r fr env' stg.preExit := by
  obtain ⟨vals, hi, hbv⟩ := hrun.cont_step (by
    obtain ⟨_, _, _, _, _, heq⟩ := splitCheckIndex2_i1_cmp hok hi2
    rw [heq]; exact ⟨nofun, nofun, nofun⟩)
  exact splitCheckIndex2_step1 hok hi2 hinv hi hbv

/-- A comparison neither exits nor is `ub`. -/
theorem stepInst_cmp_noHalt {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {st : Fe.Sonatina.H.State}
    (cop : Fe.Sonatina.CmpOp) (lhs rhs : Fe.Sonatina.Operand) :
    (∀ e, stepInst c I env st (.base (.cmp cop lhs rhs)) ≠ .exit e) ∧
      stepInst c I env st (.base (.cmp cop lhs rhs)) ≠ .ub := by
  constructor
  · intro e h; simp only [stepInst] at h; repeat' (split at h)
    all_goals cases h
  · intro h; simp only [stepInst] at h; repeat' (split at h)
    all_goals cases h

/-- The first of a two-instruction index check's instructions, a comparison, does not halt. -/
theorem splitCheckIndex2_noHalt {S : HSection} {I : ExecutionEnv} {hs : Fe.Sonatina.H.State} {stg : SplitStage}
    {i2 : HStmt} {out : Fe.Sonatina.H.Outcome} (hok : SplitStageOk P b r stg) (hi2 : stg.tailInst2? = some i2)
    (hrun : InstRun S I env hs stg.tailInst (.halt out)) : False := by
  obtain ⟨_, _, cop, lhs, rhs, heq⟩ := splitCheckIndex2_i1_cmp hok hi2
  have hno := stepInst_cmp_noHalt (c := S.ctx) (I := I) (env := env) (st := hs) cop lhs rhs
  cases hrun with
  | exit hi => rw [heq] at hi; exact hno.1 _ hi
  | ub hi => rw [heq] at hi; exact hno.2 hi
  | exhausted hi => rw [heq] at hi; cases hi

theorem HeadSlot2.inst_noCall (s2 : HeadSlot2) (g : String) (ops : List Fe.Sonatina.Operand) :
    s2.inst.inst ≠ .base (.call g ops) := by
  unfold HeadSlot2.inst
  split <;> nofun

theorem SplitStage.tailInst_noCall (stg : SplitStage) (g : String) (ops : List Fe.Sonatina.Operand) :
    stg.tailInst.inst ≠ .base (.call g ops) := by
  unfold SplitStage.tailInst
  split <;> nofun

theorem HeadDynLit.remInsts_ne_nil (dl : DynString.HeadDynLit) : dl.remInsts ≠ [] := by
  cases dl with | mk _ _ _ _ _ stg => cases stg <;> simp [DynString.HeadDynLit.remInsts]

theorem HeadDynLit.remInsts_head_noCall {dl : DynString.HeadDynLit} {i : HStmt} {rem : List HStmt}
    (h : dl.remInsts = i :: rem) (g : String) (ops : List Fe.Sonatina.Operand) :
    i.inst ≠ .base (.call g ops) := by
  cases dl with
  | mk _ _ _ _ _ stg =>
    cases stg <;> simp [DynString.HeadDynLit.remInsts] at h <;> rw [← h.1] <;> nofun

theorem dynStringLitStmtOk_first_noCall {B : Budgets} {budget : Nat}
    {structs : List (String × List Fe.Sonatina.Ty)} {i : HStmt} {tail : List HStmt}
    {g : String} {ops : List Fe.Sonatina.Operand}
    (hok : DynString.dynStringLitStmtOk B budget structs P b r a st (i :: tail) = some a') :
    i.inst ≠ .base (.call g ops) := by
  intro hsi
  unfold DynString.dynStringLitStmtOk at hok
  split at hok; · cases hok
  cases hsk : st.kind <;> rw [hsk] at hok <;> try (cases hok)
  next v rhs =>
    cases rhs <;> try (cases hok)
    next c =>
      cases c <;> try (cases hok)
      next cv =>
        cases cv <;> try (cases hok)
        next ty hex =>
          dsimp only at hok
          split at hok <;> try (cases hok)
          split at hok <;> try (cases hok)
          cases i with | mk dsts inst => simp only at hsi; subst hsi; simp at hok

end Stmt

/-! ## Runs of statements -/

variable {P : Program} {fns : List FnRec} {regionLen : Nat} {creations : List (String × ByteArray)}
  {I : ExecutionEnv}

/-- Statements of the block `blk` from the frame's on: `segs`'s, in order. -/
def Aligned (blk : Block) (fr : Frame) (segs : List (Statement × List HStmt)) : Prop :=
  ∀ (j : Nat) (st : Statement), (segs.map (·.1))[j]? = some st → blk.statements[fr.stmt + j]? = some st

theorem Aligned.at {blk : Block} {fr : Frame} {segs : List (Statement × List HStmt)} {j : Nat} {st : Statement}
    (hal : Aligned blk fr segs) (hj : (segs.map (·.1))[j]? = some st) : blk.statements[fr.stmt + j]? = some st :=
  hal j st hj

/-- The statements no U instruction carries: `Sim`. -/
theorem segs0_run {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {zeroRet : List String}
    {base : Nat} {b : Body} {r : FnRec}
    {blk : Block} {env : HEnv} {rest : List Frame} {hs : Fe.Sonatina.H.State} :
    ∀ {segs : List (Statement × List HStmt)} {a a' : Abs} {G : W} {s : InterpState} {w : World} {fr : Frame},
    (∀ x ∈ segs, x.2 = []) → segsOkB B structs P fns b r a segs zeroRet = some a' → Aligned blk fr segs →
    b.blocks[fr.block]? = some blk → Inv G s base P b r fr env a → StRel G s w hs →
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' segs.length (.cont env hs)
  | [], a, a', G, s, w, fr, _, h, _, _, hinv, hrel => by
    simp only [segsOkB, Option.some.injEq] at h
    subst h
    exact Sim.refl hinv hrel
  | ⟨st, seg⟩ :: segs, a, a', G, s, w, fr, h0, h, hal, hb, hinv, hrel => by
    have hseg : seg = [] := h0 _ List.mem_cons_self
    subst hseg
    simp only [segsOkB] at h
    split at h
    · next a₁ hp =>
      have hat : AtStmt fr blk st := hinv.atStmt hb (by simpa using hal 0 st (by simp))
      rw [List.length_cons, Nat.add_comm]
      refine Sim.bind (stmt0_sound hp hinv hat hrel) ?_
      intro G₁ s₁ w₁ fr₁ _ _ hb₁ hst₁ hinv₁ hrel₁
      have hal₁ : Aligned blk fr₁ segs := by
        intro j st' hj
        have := hal (j + 1) st' (by simpa using hj)
        rw [hst₁, show fr.stmt + 1 + j = fr.stmt + (j + 1) by omega]
        exact this
      exact segs0_run (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) h hal₁ (hb₁ ▸ hb) hinv₁ hrel₁
    · cases h

/-- The statements before, at and after a range, where they stand in the block. -/
theorem alignedAt_split {blk : Block} {k : Nat} {pre post : List (Statement × List HStmt)} {st : Statement}
    {seg : List HStmt}
    (h : ∀ j st', ((pre ++ (st, seg) :: post).map (·.1))[j]? = some st' → blk.statements[k + j]? = some st') :
    (∀ j st', (pre.map (·.1))[j]? = some st' → blk.statements[k + j]? = some st') ∧
      blk.statements[k + pre.length]? = some st ∧
      ∀ j st', (post.map (·.1))[j]? = some st' → blk.statements[k + pre.length + 1 + j]? = some st' := by
  refine ⟨fun j st' hj => h j st' ?_, h pre.length st (by simp), fun j st' hj => ?_⟩
  · simp only [List.map_append, List.map_cons]
    rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
    exact hj
  · have hlen : (pre.map (·.1)).length = pre.length := by simp
    have := h (pre.length + 1 + j) st' (by
      simp only [List.map_append, List.map_cons]
      rw [List.getElem?_append_right (by omega), hlen,
        show pre.length + 1 + j - pre.length = j + 1 by omega, List.getElem?_cons_succ]
      exact hj)
    rw [show k + pre.length + 1 + j = k + (pre.length + 1 + j) by omega]
    exact this

/-- The statements before, at and after the first U instruction, aligned with the block. -/
theorem aligned_split {blk : Block} {fr : Frame} {pre post : List (Statement × List HStmt)} {st : Statement}
    {seg : List HStmt} (h : Aligned blk fr (pre ++ (st, seg) :: post)) :
    Aligned blk fr pre ∧ blk.statements[fr.stmt + pre.length]? = some st ∧
      ∀ fr' : Frame, fr'.stmt = fr.stmt + pre.length + 1 → Aligned blk fr' post :=
  let ⟨h1, h2, h3⟩ := alignedAt_split h
  ⟨h1, h2, fun fr' hst j st' hj => by rw [hst]; exact h3 j st' hj⟩


/-- Optional tail at the end of a U block after its regular segments: none, a split check, or a 1-instruction
    `enum.tag` terminator prefix. -/
inductive BodyTail where
  | none
  | split (stg : SplitStage)
  | enumTag (tv : Nat) (ty : Fe.Sonatina.Ty) (u : Nat) (op : ValueId) (vs : Variants)

private theorem enumTag_inst_step {S : HSection} {I : ExecutionEnv} {G : W} {s : InterpState} {base : Nat}
    {P : Program} {b : Body} {r : FnRec} {fr : Frame} {env env' : HEnv} {a : Abs} {hs hs' : Fe.Sonatina.H.State}
    {tv : Nat} {ty : Fe.Sonatina.Ty} {u : Nat} {op : ValueId} {vs : Variants}
    (htv : tv ∉ a.dU) (hcls : a.cls op = some (.enum vs)) (hval : r.val op = some (.var u))
    (hinv : Inv G s base P b r fr env a)
    (hrun : InstRun S I env hs ⟨[(tv, ty)], .enumTag (.var u)⟩ (.cont env' hs')) :
    hs' = hs ∧ Inv G s base P b r fr env' a ∧
      ∀ tb tag hfs, env'[u]? = some (.agg [.int tb tag, .agg hfs]) → env'[tv]? = some (.int tb tag) := by
  obtain ⟨x, _, hrx⟩ := hinv.vals op (.enum vs) hcls
  rw [hval, Option.bind_some] at hrx
  have hinvE : ∃ tb tag hfs, env[u]? = some (.agg [.int tb tag, .agg hfs]) := by
    cases he : env[u]? with
    | none => simp [evalOp, he] at hrx; cases x with | ref r => cases r <;> exact False.elim hrx | _ => exact False.elim hrx
    | some v =>
      simp only [evalOp, he] at hrx
      cases x with
      | variant tag xs =>
        cases v with
        | agg hvs =>
          obtain ⟨tb, hfs, rfl, -⟩ := hrx
          exact ⟨tb, tag, hfs, rfl⟩
        | _ => exact False.elim hrx
      | ref r => cases r <;> cases v <;> exact False.elim hrx
      | _ => cases v <;> exact False.elim hrx
  obtain ⟨tb, tag, hfs, heu⟩ := hinvE
  have hst : stepInst S.ctx I env hs (.enumTag (.var u)) = .ok [.int tb tag] hs := by
    simp [stepInst, evalOp, heu, Fe.Sonatina.H.Val.enumParts]
  cases hrun with
  | step hi hbv =>
    rw [hst] at hi; cases hi
    have henv := bindVals_one hbv
    subst henv
    have hag : ∀ k ∈ a.dU, (env.insert tv (.int tb tag))[k]? = env[k]? :=
      fun k hk => insert_ne (fun h => htv (h ▸ hk))
    have huIn : u ∈ a.dU := hinv.rho op (.enum vs) hcls u hval
    have hne : tv ≠ u := fun h => htv (h ▸ huIn)
    have hinv' : Inv G s base P b r fr (env.insert tv (.int tb tag)) a :=
      ⟨hinv.work, hinv.pending, hinv.borrows, hinv.sessions,
        fun v c hv => let ⟨y, hy, hr⟩ := hinv.vals v c hv
          ⟨y, hy, by rwa [bind_evalOp_agree (hinv.rho v c hv) hag]⟩,
        hinv.rho, hinv.roots.agree (fun j hj => hag j (hinv.varsIn j hj)), hinv.varsIn,
        hinv.body, hinv.flags, hinv.envSize, hinv.baseLe,
        fun k off len hw => let ⟨hk', hwr⟩ := hinv.written k off len hw
          ⟨hk', fun blk o he => hwr blk o (by rwa [← hag k hk'])⟩,
        hinv.spent, hinv.extIn, hinv.extSnaps,
        fun u' k' ht => let ⟨hu', tb0, hs0, he0⟩ := hinv.tags u' k' ht
          ⟨hu', tb0, hs0, by rwa [hag u' hu']⟩⟩
    refine ⟨rfl, hinv', fun tb' tag' hfs' heu' => ?_⟩
    rw [insert_ne hne, heu] at heu'
    simp only [Option.some.injEq, Fe.Sonatina.H.Val.agg.injEq, List.cons.injEq, Fe.Sonatina.H.Val.int.injEq,
      and_true] at heu'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heu'
    simp
  | alloca hi => simp at hi
  | objAlloc hi => simp at hi
  | malloc hi => simp at hi

private theorem enumTag_inst_noHalt {S : HSection} {I : ExecutionEnv} {G : W} {s : InterpState} {base : Nat}
    {P : Program} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a : Abs} {hs : Fe.Sonatina.H.State}
    {out : Fe.Sonatina.H.Outcome} {tv : Nat} {ty : Fe.Sonatina.Ty} {u : Nat} {op : ValueId} {vs : Variants}
    (hcls : a.cls op = some (.enum vs)) (hval : r.val op = some (.var u))
    (hinv : Inv G s base P b r fr env a)
    (hrun : InstRun S I env hs ⟨[(tv, ty)], .enumTag (.var u)⟩ (.halt out)) : False := by
  obtain ⟨x, _, hrx⟩ := hinv.vals op (.enum vs) hcls
  rw [hval, Option.bind_some] at hrx
  have hinvE : ∃ tb tag hfs, env[u]? = some (.agg [.int tb tag, .agg hfs]) := by
    cases he : env[u]? with
    | none => simp [evalOp, he] at hrx; cases x with | ref r => cases r <;> exact False.elim hrx | _ => exact False.elim hrx
    | some v =>
      simp only [evalOp, he] at hrx
      cases x with
      | variant tag xs =>
        cases v with
        | agg hvs =>
          obtain ⟨tb, hfs, rfl, -⟩ := hrx
          exact ⟨tb, tag, hfs, rfl⟩
        | _ => exact False.elim hrx
      | ref r => cases r <;> cases v <;> exact False.elim hrx
      | _ => cases v <;> exact False.elim hrx
  obtain ⟨tb, tag, hfs, heu⟩ := hinvE
  have hst : stepInst S.ctx I env hs (.enumTag (.var u)) = .ok [.int tb tag] hs := by
    simp [stepInst, evalOp, heu, Fe.Sonatina.H.Val.enumParts]
  cases hrun with
  | exit hi => rw [hst] at hi; cases hi
  | ub hi => rw [hst] at hi; cases hi
  | exhausted hi => simp at hi

/-- Post-condition of running a segment list optionally headed by a `HeadDiv` instruction and optionally tailed by
    a `SplitStage` check (`SplitTarget`) or an `enum.tag` terminator prefix. -/
def BodyPost (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (base : Nat) (b : Body) (r : FnRec)
    (blk : Block) (tail : BodyTail) (rest : List Frame) (G : W) (s : InterpState) (w : World) (fr : Frame)
    (a : Abs) (n : Nat) : BOut → Prop
  | .cont env hs =>
    ∃ G' s' w' fr', G ≤ G' ∧ CellsKeep base s s' G G' ∧
      Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧ fr'.block = fr.block ∧ fr'.stmt = fr.stmt + n ∧
      Inv G' s' base P b r fr' env a ∧ StRel G' s' w' hs ∧
      (∀ stg, tail = .split stg →
        AtStmt fr' blk stg.splitStmt ∧
        (∀ dest, stepTerm I env hs stg.bU.term = .goto dest → SplitTarget P host I base b r rest G' s' w' fr' env stg dest) ∧
        (∀ vals, stepTerm I env hs stg.bU.term ≠ .ret vals) ∧
        (∀ out, stepTerm I env hs stg.bU.term ≠ .halt out)) ∧
      (∀ tv ty u op vs, tail = .enumTag tv ty u op vs →
        ∀ tb tag hfs, env[u]? = some (.agg [.int tb tag, .agg hfs]) → env[tv]? = some (.int tb tag))
  | .halt out =>
    ∃ e, (∃ m s' w', Steps P host I ⟨fr :: rest⟩ s w m s' w' ∧ StepExits P host I m s' w' e) ∧ OutMatches out e

theorem BodyPost.toSim {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {blk : Block} {tail : BodyTail} {rest : List Frame} {G : W} {s : InterpState} {w : World}
    {fr : Frame} {a : Abs} {n : Nat} {o : BOut} (h : BodyPost P host I base b r blk tail rest G s w fr a n o) :
    Sim P host I base b r rest G s w fr a n o := by
  cases o with
  | cont env hs =>
    obtain ⟨G', s', w', fr', hG, hk, hst, hb, hn, hinv, hrel, -, -⟩ := h
    exact ⟨G', s', w', fr', hG, hk, hst, hb, hn, hinv, hrel⟩
  | halt out => exact h

theorem BodyPost.ofSim {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {blk : Block} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame} {a : Abs}
    {n : Nat} {o : BOut} (h : Sim P host I base b r rest G s w fr a n o) :
    BodyPost P host I base b r blk .none rest G s w fr a n o := by
  cases o with
  | cont env hs =>
    obtain ⟨G', s', w', fr', hG, hk, hst, hb, hn, hinv, hrel⟩ := h
    exact ⟨G', s', w', fr', hG, hk, hst, hb, hn, hinv, hrel, (fun _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩
  | halt out => exact h

theorem BodyPost.halt {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {blk : Block} {tail : BodyTail} {rest : List Frame} {G : W} {s : InterpState} {w : World}
    {fr : Frame} {a₁ a₂ : Abs} {n₁ n₂ : Nat} {out : Fe.Sonatina.H.Outcome}
    (h : Sim P host I base b r rest G s w fr a₁ n₁ (.halt out)) :
    BodyPost P host I base b r blk tail rest G s w fr a₂ n₂ (.halt out) := h

theorem Sim.bind_post {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {blk : Block} {tail : BodyTail} {rest : List Frame} {G : W} {s : InterpState} {w : World}
    {fr : Frame} {a₁ a₂ : Abs} {n₁ n₂ : Nat} {env₁ : HEnv} {hs₁ : Fe.Sonatina.H.State} {o : BOut}
    (h₁ : Sim P host I base b r rest G s w fr a₁ n₁ (.cont env₁ hs₁))
    (h₂ : ∀ {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame}, G ≤ G₁ → CellsKeep base s s₁ G G₁ →
      Steps P host I ⟨fr :: rest⟩ s w ⟨fr₁ :: rest⟩ s₁ w₁ → fr₁.block = fr.block → fr₁.stmt = fr.stmt + n₁ →
      Inv G₁ s₁ base P b r fr₁ env₁ a₁ → StRel G₁ s₁ w₁ hs₁ →
      BodyPost P host I base b r blk tail rest G₁ s₁ w₁ fr₁ a₂ n₂ o) :
    BodyPost P host I base b r blk tail rest G s w fr a₂ (n₁ + n₂) o := by
  obtain ⟨G₁, s₁, w₁, fr₁, hG₁, hk₁, hst₁, hb₁, hn₁, hinv₁, hrel₁⟩ := h₁
  have hrest := h₂ hG₁ hk₁ hst₁ hb₁ hn₁ hinv₁ hrel₁
  cases o with
  | cont env hs =>
    obtain ⟨G₂, s₂, w₂, fr₂, hG₂, hk₂, hst₂, hb₂, hn₂, hinv₂, hrel₂, htail⟩ := hrest
    exact ⟨G₂, s₂, w₂, fr₂, W.le_trans hG₁ hG₂, hk₁.trans hk₂ hG₁.2.2.2.1, hst₁.trans hst₂, hb₂.trans hb₁,
      by rw [hn₂, hn₁, Nat.add_assoc], hinv₂, hrel₂, htail⟩
  | halt out =>
    obtain ⟨e, ⟨m, s₂, w₂, hst₂, hx⟩, hm⟩ := hrest
    exact ⟨e, ⟨m, s₂, w₂, hst₁.trans hst₂, hx⟩, hm⟩

theorem BodyPost.preSteps {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {blk : Block} {tail : BodyTail} {rest : List Frame} {G G₁ : W} {s s₁ : InterpState}
    {w w₁ : World} {fr fr₁ : Frame} {a : Abs} {n : Nat} {o : BOut}
    (hG₁ : G ≤ G₁) (hk₁ : CellsKeep base s s₁ G G₁)
    (hst₁ : Steps P host I ⟨fr :: rest⟩ s w ⟨fr₁ :: rest⟩ s₁ w₁)
    (hb₁ : fr₁.block = fr.block) (hn₁ : fr₁.stmt = fr.stmt)
    (hrest : BodyPost P host I base b r blk tail rest G₁ s₁ w₁ fr₁ a n o) :
    BodyPost P host I base b r blk tail rest G s w fr a n o := by
  cases o with
  | cont env hs =>
    obtain ⟨G₂, s₂, w₂, fr₂, hG₂, hk₂, hst₂, hb₂, hn₂, hinv₂, hrel₂, htail⟩ := hrest
    exact ⟨G₂, s₂, w₂, fr₂, W.le_trans hG₁ hG₂, hk₁.trans hk₂ hG₁.2.2.2.1, hst₁.trans hst₂, hb₂.trans hb₁,
      by rw [hn₂, hn₁], hinv₂, hrel₂, htail⟩
  | halt out =>
    obtain ⟨e, ⟨m, s₂, w₂, hst₂, hx⟩, hm⟩ := hrest
    exact ⟨e, ⟨m, s₂, w₂, hst₁.trans hst₂, hx⟩, hm⟩

inductive BodyHead where
  | nil
  | div (hd : HeadDiv)
  | op2 (h2 : HeadOp2)
  | slot2 (s2 : HeadSlot2)
  | obj2 (o2 : HeadObj2)
  | split2 (sp2 : HeadSplit2)
  | stateWalk (sw : HeadStateWalk)
  | dynLit (dl : DynString.HeadDynLit)

def tailInsts : BodyHead → BodyTail → List HStmt
  | .split2 _, _ => []
  | _, .none => []
  | _, .split stg => stg.tailInsts
  | _, .enumTag tv ty u _ _ => [⟨[(tv, ty)], .enumTag (.var u)⟩]

@[simp]
def BodyHead.ofDiv : Option HeadDiv → BodyHead
  | none => .nil
  | some hd => .div hd

@[simp]
theorem tailInsts_ofDiv (hd : Option HeadDiv) (t : BodyTail) :
    tailInsts (BodyHead.ofDiv hd) t = tailInsts .nil t := by
  cases hd <;> cases t <;> rfl

@[simp]
theorem tailInsts_nil_eq (t : BodyTail) :
    tailInsts .nil t = match t with
      | .none => []
      | .split stg => stg.tailInsts
      | .enumTag tv ty u _ _ => [⟨[(tv, ty)], .enumTag (.var u)⟩] := by
  cases t <;> rfl

@[simp]
theorem tailInsts_div (hd : HeadDiv) (t : BodyTail) : tailInsts (.div hd) t = tailInsts .nil t := by
  cases t <;> rfl

@[simp]
theorem tailInsts_op2 (h2 : HeadOp2) (t : BodyTail) : tailInsts (.op2 h2) t = tailInsts .nil t := by
  cases t <;> rfl

@[simp]
theorem tailInsts_slot2 (s2 : HeadSlot2) (t : BodyTail) : tailInsts (.slot2 s2) t = tailInsts .nil t := by
  cases t <;> rfl

@[simp]
theorem tailInsts_obj2 (o2 : HeadObj2) (t : BodyTail) : tailInsts (.obj2 o2) t = tailInsts .nil t := by
  cases t <;> rfl

@[simp]
theorem tailInsts_stateWalk (sw : HeadStateWalk) (t : BodyTail) :
    tailInsts (.stateWalk sw) t = tailInsts .nil t := by
  cases t <;> rfl

@[simp]
theorem tailInsts_dynLit (dl : DynString.HeadDynLit) (t : BodyTail) :
    tailInsts (.dynLit dl) t = tailInsts .nil t := by
  cases t <;> rfl

def segsAtStmt0 (fr : Frame) : BodyHead → Nat
  | .nil => fr.stmt
  | .div _ => fr.stmt + 1
  | .op2 _ => fr.stmt + 1
  | .slot2 _ => fr.stmt + 1
  | .obj2 _ => fr.stmt + 1
  | .split2 _ => fr.stmt
  | .stateWalk _ => fr.stmt + 1
  | .dynLit _ => fr.stmt + 1

@[simp]
theorem segsAtStmt0_nil (fr : Frame) : segsAtStmt0 fr .nil = fr.stmt := rfl

theorem segsAtStmt0_ofDiv (fr : Frame) (hd : Option HeadDiv) :
    segsAtStmt0 fr (BodyHead.ofDiv hd) = fr.stmt + (if hd.isSome then 1 else 0) := by
  cases hd <;> simp [BodyHead.ofDiv, segsAtStmt0]

def segsStepCount (segs : List (Statement × List HStmt)) : BodyHead → Nat
  | .nil => segs.length
  | .div _ => 1 + segs.length
  | .op2 _ => 1 + segs.length
  | .slot2 _ => 1 + segs.length
  | .obj2 _ => 1 + segs.length
  | .split2 _ => 0
  | .stateWalk _ => 1 + segs.length
  | .dynLit _ => 1 + segs.length

@[simp]
theorem segsStepCount_nil (segs : List (Statement × List HStmt)) : segsStepCount segs .nil = segs.length := rfl

theorem segsStepCount_ofDiv (segs : List (Statement × List HStmt)) (hd : Option HeadDiv) :
    segsStepCount segs (BodyHead.ofDiv hd) = (if hd.isSome then 1 else 0) + segs.length := by
  cases hd <;> simp [BodyHead.ofDiv, segsStepCount]

@[simp]
def bodyHeadInsts : BodyHead → List HStmt → List HStmt
  | .nil, rest => rest
  | .div hd, rest => hd.inst :: rest
  | .op2 h2, rest => h2.inst :: rest
  | .slot2 s2, rest => s2.inst :: rest
  | .obj2 o2, rest => o2.inst :: rest
  | .split2 sp2, rest => sp2.inst :: rest
  | .stateWalk sw, rest => sw.remInsts ++ rest
  | .dynLit dl, rest => dl.remInsts ++ rest

def segsBaseInv (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (fns : List FnRec)
    (b : Body) (r : FnRec) (blk : Block) (G : W) (s : InterpState) (base : Nat) (fr : Frame) (env : HEnv) (a : Abs) :
    BodyHead → Prop
  | .nil => Inv G s base P b r fr env a
  | .div hd => Inv G s base P b r fr env hd.preExit ∧ hd.postExit = a ∧ hd.Valid P b r fr env ∧ AtStmt fr blk hd.st
  | .op2 h2 => Inv G s base P b r fr env h2.midAbs ∧ h2.postExit = a ∧ h2.Valid P b r fr env ∧ AtStmt fr blk h2.st
  | .slot2 s2 => Inv G s base P b r fr env s2.midAbs ∧ s2.postExit = a ∧ s2.Valid P b r fr env ∧ AtStmt fr blk s2.st
  | .obj2 o2 => Inv G s base P b r fr env o2.midAbs ∧ o2.postExit = a ∧ o2.Valid structs P b r G s fr env ∧ AtStmt fr blk o2.st
  | .split2 sp2 => sp2.Valid P b r fr env ∧ Inv G s base P b r fr env sp2.stg.preExit ∧ AtStmt fr blk sp2.stg.splitStmt
  | .stateWalk sw => sw.B = B ∧ sw.myBudget = budgetOf B r.symbol ∧ sw.a' = a ∧ sw.Valid P fns b r blk G s base fr env
  | .dynLit dl => dl.exitAbs = a

/-- State relation carried at a `BodyHead`: `StRel` normally, or `HeadDynLit.Valid` mid-literal where `hs` matches an
    intermediate world `wCur` while `w` is the pre-statement spec world. -/
def segsRel (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (b : Body) (r : FnRec)
    (blk : Block) (G : W) (s : InterpState) (w : World) (hs : Fe.Sonatina.H.State)
    (base : Nat) (fr : Frame) (env : HEnv) : BodyHead → Prop
  | .dynLit dl => dl.Valid structs P b r base G s w hs fr env blk
  | _ => StRel G s w hs

theorem segsRel_ofDiv {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {b : Body} {r : FnRec}
    {blk : Block} {G : W} {s : InterpState} {w : World} {hs : Fe.Sonatina.H.State}
    {base : Nat} {fr : Frame} {env : HEnv} (hd : Option HeadDiv) (h : StRel G s w hs) :
    segsRel structs P b r blk G s w hs base fr env (BodyHead.ofDiv hd) := by
  cases hd <;> exact h

/-- What a run of a block's statements from a statement boundary gives the spec: the motive of `ExecBody`. -/
def BodyMotive (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (zeroRet : List String)
    (P : Program) (fns : List FnRec)
    (regionLen : Nat) (creations : List (String × ByteArray)) (I : ExecutionEnv) (env : HEnv) (stmts : List HStmt)
    (hs : Fe.Sonatina.H.State) (o : BOut) : Prop :=
  (stmts = [] → o = .cont env hs) ∧
  ∀ (b : Body) (r : FnRec) (blk : Block) (head : BodyHead) (segs : List (Statement × List HStmt))
    (tail : BodyTail) (a a' : Abs) (base : Nat) (G : W) (s : InterpState) (w : World)
    (fr : Frame) (rest : List Frame),
    stmts = bodyHeadInsts head (segs.flatMap (·.2) ++ tailInsts head tail) →
    segsOkB B structs P fns b r a segs zeroRet = some a' →
    (∀ j st, (segs.map (·.1))[j]? = some st → blk.statements[segsAtStmt0 fr head + j]? = some st) →
    (∀ stg, tail = .split stg → SplitStageOk P b r stg ∧ stg.preExit = a' ∧
      blk.statements[fr.stmt + segsStepCount segs head]? = some stg.splitStmt) →
    (∀ tv ty u op vs, tail = .enumTag tv ty u op vs → tv ∉ a'.dU ∧ a'.cls op = some (.enum vs) ∧ r.val op = some (.var u)) →
    (∀ sp2, head = .split2 sp2 → segs = [] ∧ tail = .split sp2.stg) →
    b.blocks[fr.block]? = some blk →
    segsBaseInv B structs P fns b r blk G s base fr env a head →
    segsRel structs P b r blk G s w hs base fr env head →
    (budgetOf B r.symbol > 0 → G.req0 + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget) →
    (∀ out, o = .halt out → QuietB rest) →
    BodyPost P (specHost regionLen creations) I base b r blk tail rest G s w fr a' (segsStepCount segs head) o

/-! ## Rules for a run of statements

`body_split_cont` and `body_split_halt` read the first instruction of a block's rest by where it stands: the second of
a two-instruction statement, a division after its check, a place walk, the split at the block's end, or the first
instruction of a statement.  Each place is a rule below, which takes the simulation of that one instruction and the
induction's hypothesis for the rest of the block. -/

/-- The heap requests left to a run in the ghost world `G`, the function's whole budget still to spend. -/
def HeapRoom (B : Budgets) (r : FnRec) (G : W) : Prop :=
  budgetOf B r.symbol > 0 → G.req0 + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget

theorem HeapRoom.mono {B : Budgets} {r : FnRec} {G G' : W} (h : HeapRoom B r G) (hG : G ≤ G') : HeapRoom B r G' :=
  fun hpos => hG.2.2.2.2.1 ▸ h hpos

/-- A callee's budget fits in what is left of the caller's, `sp` of it spent before the call. -/
theorem HeapRoom.callee {B : Budgets} {r : FnRec} {G G₁ : W} {g : String} {sp : Nat} (h : HeapRoom B r G)
    (hreq : G₁.req0 = G.req0) (hsp : G₁.spent ≤ sp) (hle : sp + budgetOf B g ≤ budgetOf B r.symbol) :
    budgetOf B g > 0 → G₁.req0 + G₁.spent + budgetOf B g < Fe.Sonatina.H.heapBudget := fun hpos => by
  have hlt := h (by omega)
  omega

/-- What the block `blk` still has to run from its statement `k` on: the ranges `segs`, accepted from `a` to `a'`, then
    the split `tail`, if any. -/
structure SegsLeft (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (zeroRet : List String)
    (P : Program) (fns : List FnRec)
    (b : Body) (r : FnRec) (blk : Block) (k : Nat) (segs : List (Statement × List HStmt)) (tail : BodyTail)
    (a a' : Abs) : Prop where
  ok : segsOkB B structs P fns b r a segs zeroRet = some a'
  aligned : ∀ j st, (segs.map (·.1))[j]? = some st → blk.statements[k + j]? = some st
  tailOk : ∀ stg, tail = .split stg → SplitStageOk P b r stg ∧ stg.preExit = a' ∧
    blk.statements[k + segs.length]? = some stg.splitStmt
  tagOk : ∀ tv ty u op vs, tail = .enumTag tv ty u op vs → tv ∉ a'.dU ∧ a'.cls op = some (.enum vs) ∧ r.val op = some (.var u)

/-- The head is not the second instruction of a split, which ends its block. -/
def BodyHead.Plain : BodyHead → Prop
  | .split2 _ => False
  | _ => True

section Rules

variable {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {zeroRet : List String} {b : Body} {r : FnRec} {blk : Block}
  {head : BodyHead} {segs : List (Statement × List HStmt)} {tail : BodyTail} {a a' : Abs} {base k : Nat}
  {G : W} {s : InterpState} {w : World} {fr : Frame} {rest : List Frame} {env env' : HEnv}
  {hs hs' : Fe.Sonatina.H.State} {is : List HStmt} {o : BOut}

theorem tailInsts_eq (hne : head.Plain) (t : BodyTail) :
    tailInsts head t = tailInsts .nil t := by
  cases head with
  | split2 sp2 => exact hne.elim
  | _ => cases t <;> rfl

theorem segsAtStmt0_add (hne : head.Plain) (segs : List (Statement × List HStmt)) :
    segsAtStmt0 fr head + segs.length = fr.stmt + segsStepCount segs head := by
  cases head with
  | split2 sp2 => exact hne.elim
  | nil => rfl
  | _ => exact Nat.add_assoc ..

/-- The ranges left, around one of them. -/
theorem SegsLeft.split {pre post : List (Statement × List HStmt)} {st : Statement} {seg : List HStmt}
    (h : SegsLeft B structs zeroRet P fns b r blk k (pre ++ (st, seg) :: post) tail a a') :
    ∃ a₁ a₂, segsOkB B structs P fns b r a pre zeroRet = some a₁ ∧
      (∀ j st', (pre.map (·.1))[j]? = some st' → blk.statements[k + j]? = some st') ∧
      blk.statements[k + pre.length]? = some st ∧ stmtOkB B P fns b r a₁ st seg structs zeroRet = some a₂ ∧
      SegsLeft B structs zeroRet P fns b r blk (k + pre.length + 1) post tail a₂ a' := by
  obtain ⟨a₁, a₂, h1, h2, h3⟩ := segsOk_append h.ok
  obtain ⟨hpre, hst, hpost⟩ := alignedAt_split h.aligned
  refine ⟨a₁, a₂, h1, hpre, hst, h2, h3, hpost, fun stg ht => ?_, h.tagOk⟩
  obtain ⟨hok, ha, hstg⟩ := h.tailOk stg ht
  refine ⟨hok, ha, ?_⟩
  rw [show k + pre.length + 1 + post.length = k + (pre ++ (st, seg) :: post).length by
    simp only [List.length_append, List.length_cons]; omega]
  exact hstg

/-- The rest of a block, from a statement boundary or inside a statement, by the induction's hypothesis. -/
theorem BodyMotive.goOn (ih : BodyMotive B structs zeroRet P fns regionLen creations I env is hs o)
    (hne : head.Plain) (his : is = bodyHeadInsts head (segs.flatMap (·.2) ++ tailInsts .nil tail))
    (hl : SegsLeft B structs zeroRet P fns b r blk (segsAtStmt0 fr head) segs tail a a') (hb : b.blocks[fr.block]? = some blk)
    (hbi : segsBaseInv B structs P fns b r blk G s base fr env a head)
    (hrel : segsRel structs P b r blk G s w hs base fr env head)
    (hbd : HeapRoom B r G) (hq : ∀ out, o = .halt out → QuietB rest) :
    BodyPost P (specHost regionLen creations) I base b r blk tail rest G s w fr a' (segsStepCount segs head) o :=
  ih.2 b r blk head segs tail a a' base G s w fr rest (by rw [tailInsts_eq hne]; exact his) hl.ok hl.aligned
    (fun stg ht => by rw [← segsAtStmt0_add hne]; exact hl.tailOk stg ht) hl.tagOk (fun sp2 h => by subst h; exact hne.elim)
    hb hbi hrel hbd hq

/-- **After a statement**: it is simulated, and the rest of the block goes on from the next one. -/
theorem BodyMotive.afterStmt (ih : BodyMotive B structs zeroRet P fns regionLen creations I env' is hs' o)
    (hsim : Sim P (specHost regionLen creations) I base b r rest G s w fr a 1 (.cont env' hs'))
    (his : is = segs.flatMap (·.2) ++ tailInsts .nil tail)
    (hl : SegsLeft B structs zeroRet P fns b r blk (fr.stmt + 1) segs tail a a') (hb : b.blocks[fr.block]? = some blk)
    (hbd : HeapRoom B r G) (hq : ∀ out, o = .halt out → QuietB rest) :
    BodyPost P (specHost regionLen creations) I base b r blk tail rest G s w fr a' (1 + segs.length) o := by
  refine Sim.bind_post hsim ?_
  intro G₂ s₂ w₂ fr₂ hG₂ _ _ hb₂ hn₂ hinv₂ hrel₂
  exact ih.goOn (head := .nil) trivial his (by rw [segsAtStmt0_nil, hn₂]; exact hl) (by rw [hb₂]; exact hb) hinv₂ hrel₂
    (hbd.mono hG₂) hq

/-- **After an instruction of a place walk**: the walk goes on, or its statement is done. -/
theorem BodyMotive.afterWalk {rem : List HStmt} (ih : BodyMotive B structs zeroRet P fns regionLen creations I env' is hs' o)
    (hres : WalkStepRes B (budgetOf B r.symbol) P (specHost regionLen creations) I fns base b r blk rest G s w fr a rem
      (.cont env' hs'))
    (his : is = rem ++ (segs.flatMap (·.2) ++ tailInsts .nil tail))
    (hl : SegsLeft B structs zeroRet P fns b r blk (fr.stmt + 1) segs tail a a') (hb : b.blocks[fr.block]? = some blk)
    (hbd : HeapRoom B r G) (hq : ∀ out, o = .halt out → QuietB rest) :
    BodyPost P (specHost regionLen creations) I base b r blk tail rest G s w fr a' (1 + segs.length) o := by
  cases hres with
  | contWalk hG₂ hk₂ hst₂ hb₂ hn₂ hB' hmy' hrest' ha'' hval' hrel' =>
    refine BodyPost.preSteps hG₂ hk₂ hst₂ hb₂ hn₂ ?_
    exact ih.goOn (head := .stateWalk _) trivial (by simp only [bodyHeadInsts, hrest']; exact his)
      (by rw [segsAtStmt0, hn₂]; exact hl) (by rw [hb₂]; exact hb) ⟨hB', hmy', ha'', hval'⟩ hrel' (hbd.mono hG₂) hq
  | done hnil hsim =>
    subst hnil
    exact ih.afterStmt hsim (by simpa using his) hl hb hbd hq

/-- **After an instruction of a `DynString` literal**: the literal goes on, or its statement is done. -/
theorem BodyMotive.afterDynLit {rem : List HStmt} (ih : BodyMotive B structs zeroRet P fns regionLen creations I env' is hs' o)
    (hres : DynString.DynLitStep structs P regionLen creations I base b r blk rest G s w fr a rem (.cont env' hs'))
    (his : is = rem ++ (segs.flatMap (·.2) ++ tailInsts .nil tail))
    (hl : SegsLeft B structs zeroRet P fns b r blk (fr.stmt + 1) segs tail a a') (hb : b.blocks[fr.block]? = some blk)
    (hbd : HeapRoom B r G) (hq : ∀ out, o = .halt out → QuietB rest) :
    BodyPost P (specHost regionLen creations) I base b r blk tail rest G s w fr a' (1 + segs.length) o := by
  cases hres with
  | cont dl' G₂ _ _ hG₂ hObjs₂ hval' hexit' =>
    refine BodyPost.preSteps hG₂
      ⟨Nat.le_refl _, fun _ _ _ => rfl, fun e he _ => ⟨e, hObjs₂ ▸ he, rfl⟩, fun _ _ x hx => ⟨x, hx⟩⟩
      (.refl _ _ _) rfl rfl ?_
    exact ih.goOn (head := .dynLit dl') trivial (by simp only [bodyHeadInsts]; exact his)
      (by rw [segsAtStmt0]; exact hl) hb hexit' hval' (hbd.mono hG₂) hq
  | done hsim =>
    exact ih.afterStmt hsim (by simpa using his) hl hb hbd hq

/-- **Between a statement's two instructions**: the second one's head carries what the first one left. -/
theorem midHead {i2 : HStmt} {st : Statement} (hat : AtStmt fr blk st)
    (h : (∃ h2 : HeadOp2, h2.inst = i2 ∧ h2.st = st ∧ h2.preExit = a ∧ h2.postExit = a' ∧
          h2.Valid P b r fr env ∧ Inv G s base P b r fr env h2.midAbs) ∨
        (∃ s2 : HeadSlot2, s2.inst = i2 ∧ s2.st = st ∧ s2.preExit = a ∧ s2.postExit = a' ∧
          s2.Valid P b r fr env ∧ Inv G s base P b r fr env s2.midAbs) ∨
        (∃ o2 : HeadObj2, o2.inst = i2 ∧ o2.st = st ∧ o2.preExit = a ∧ o2.postExit = a' ∧
          o2.Valid structs P b r G s fr env ∧ Inv G s base P b r fr env o2.midAbs)) :
    ∃ head : BodyHead, head.Plain ∧ (∀ l, bodyHeadInsts head l = i2 :: l) ∧
      segsAtStmt0 fr head = fr.stmt + 1 ∧ (∀ segs, segsStepCount segs head = 1 + segs.length) ∧
      segsBaseInv B structs P fns b r blk G s base fr env a' head ∧
      (∀ w hs, StRel G s w hs → segsRel structs P b r blk G s w hs base fr env head) := by
  rcases h with ⟨h2, rfl, rfl, rfl, rfl, hval, hinv⟩ | ⟨s2, rfl, rfl, rfl, rfl, hval, hinv⟩ |
    ⟨o2, rfl, rfl, rfl, rfl, hval, hinv⟩
  · exact ⟨.op2 h2, trivial, fun _ => rfl, rfl, fun _ => rfl, ⟨hinv, rfl, hval, hat⟩, fun _ _ h => h⟩
  · exact ⟨.slot2 s2, trivial, fun _ => rfl, rfl, fun _ => rfl, ⟨hinv, rfl, hval, hat⟩, fun _ _ h => h⟩
  · exact ⟨.obj2 o2, trivial, fun _ => rfl, rfl, fun _ => rfl, ⟨hinv, rfl, hval, hat⟩, fun _ _ h => h⟩

/-- **After the first instruction of a two-instruction split**: the second one, at the same statement. -/
theorem BodyMotive.afterSplit1 {sp2 : HeadSplit2} (ih : BodyMotive B structs zeroRet P fns regionLen creations I env' is hs' o)
    (his : is = [sp2.inst]) (hok : SplitStageOk P b r sp2.stg) (hval : sp2.Valid P b r fr env')
    (hinv : Inv G s base P b r fr env' sp2.stg.preExit) (hat : AtStmt fr blk sp2.stg.splitStmt)
    (hb : b.blocks[fr.block]? = some blk) (hrel : StRel G s w hs') (hbd : HeapRoom B r G)
    (hq : ∀ out, o = .halt out → QuietB rest) :
    BodyPost P (specHost regionLen creations) I base b r blk (.split sp2.stg) rest G s w fr sp2.stg.preExit 0 o :=
  ih.2 b r blk (.split2 sp2) [] (.split sp2.stg) sp2.stg.preExit sp2.stg.preExit base G s w fr rest
    (by simpa [bodyHeadInsts, tailInsts] using his) rfl (fun _ _ hj => by cases hj)
    (fun stg ht => by cases ht; exact ⟨hok, rfl, hat.stmt⟩) (fun _ _ _ _ _ ht => by cases ht)
    (fun sp2' h => by cases h; exact ⟨rfl, rfl⟩) hb
    ⟨hval, hinv, hat⟩ hrel hbd hq

end Rules

/-- The first instruction of a block's rest goes on, by where it stands, then the rest by the hypothesis `ih`. -/
theorem body_split_cont {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {b : Body} {r : FnRec}
    {blk : Block} {head : BodyHead} {segs : List (Statement × List HStmt)} {tail : BodyTail} {a a' : Abs}
    {base : Nat} {G : W} {s : InterpState} {w : World} {fr : Frame} {rest : List Frame} {env env' : HEnv}
    {hs hs' : Fe.Sonatina.H.State} {i : HStmt} {is : List HStmt} {o : BOut}
    (hst : i :: is = bodyHeadInsts head (segs.flatMap (·.2) ++ tailInsts head tail))
    (hok : segsOkB B structs P fns b r a segs zeroRet = some a')
    (hal : ∀ j st, (segs.map (·.1))[j]? = some st → blk.statements[segsAtStmt0 fr head + j]? = some st)
    (htail : ∀ stg, tail = .split stg → SplitStageOk P b r stg ∧ stg.preExit = a' ∧
      blk.statements[fr.stmt + segsStepCount segs head]? = some stg.splitStmt)
    (htag : ∀ tv ty u op vs, tail = .enumTag tv ty u op vs → tv ∉ a'.dU ∧ a'.cls op = some (.enum vs) ∧ r.val op = some (.var u))
    (hsp2 : ∀ sp2, head = .split2 sp2 → segs = [] ∧ tail = .split sp2.stg)
    (hb : b.blocks[fr.block]? = some blk)
    (hbi : segsBaseInv B structs P fns b r blk G s base fr env a head)
    (hrel : segsRel structs P b r blk G s w hs base fr env head)
    (hbd : budgetOf B r.symbol > 0 → G.req0 + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget)
    (h_head : ∀ hd : HeadDiv, head = .div hd → i = hd.inst → StRel G s w hs →
      Sim P (specHost regionLen creations) I base b r rest G s w fr hd.postExit 1 (.cont env' hs'))
    (h_head2 : ∀ h2 : HeadOp2, head = .op2 h2 → i = h2.inst → StRel G s w hs →
      Sim P (specHost regionLen creations) I base b r rest G s w fr h2.postExit 1 (.cont env' hs'))
    (h_headS2 : ∀ s2 : HeadSlot2, head = .slot2 s2 → i = s2.inst → StRel G s w hs →
      Sim P (specHost regionLen creations) I base b r rest G s w fr s2.postExit 1 (.cont env' hs'))
    (h_headO2 : ∀ o2 : HeadObj2, head = .obj2 o2 → i = o2.inst → StRel G s w hs →
      Sim P (specHost regionLen creations) I base b r rest G s w fr o2.postExit 1 (.cont env' hs'))
    (h_headSp2 : ∀ sp2 : HeadSplit2, head = .split2 sp2 → i = sp2.inst → is = [] →
      sp2.Valid P b r fr env → Inv G s base P b r fr env sp2.stg.preExit → AtStmt fr blk sp2.stg.splitStmt →
      StRel G s w hs →
      o = .cont env' hs' ∧ StRel G s w hs' ∧ Inv G s base P b r fr env' sp2.stg.preExit ∧
        (∀ dest, stepTerm I env' hs' sp2.stg.bU.term = .goto dest →
          SplitTarget P (specHost regionLen creations) I base b r rest G s w fr env' sp2.stg dest) ∧
        (∀ vals, stepTerm I env' hs' sp2.stg.bU.term ≠ .ret vals) ∧
        (∀ out, stepTerm I env' hs' sp2.stg.bU.term ≠ .halt out))
    (h_walk : ∀ {sw : HeadStateWalk} {rem' : List HStmt} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      sw.B = B → sw.myBudget = budgetOf B r.symbol → sw.remInsts = i :: rem' →
      sw.Valid P fns b r blk G₁ s₁ base fr₁ env → StRel G₁ s₁ w₁ hs → G₁.req0 = G.req0 →
      WalkStepRes B (budgetOf B r.symbol) P (specHost regionLen creations) I fns base b r blk rest G₁ s₁ w₁ fr₁
        sw.a' rem' (.cont env' hs'))
    (h_dynLit : ∀ {dl : DynString.HeadDynLit} {rem' : List HStmt},
      dl.remInsts = i :: rem' → dl.Valid structs P b r base G s w hs fr env blk →
      DynString.DynLitStep structs P regionLen creations I base b r blk rest G s w fr dl.exitAbs rem' (.cont env' hs'))
    (h_dynLitStart : ∀ {a₁ a₂ : Abs} {st : Statement} {tailSeg : List HStmt}
        {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      DynString.dynStringLitStmtOk B (budgetOf B r.symbol) structs P b r a₁ st (i :: tailSeg) = some a₂ →
      Inv G₁ s₁ base P b r fr₁ env a₁ → AtStmt fr₁ blk st → StRel G₁ s₁ w₁ hs → G₁.req0 = G.req0 →
      ∃ (dl : DynString.HeadDynLit) (G₂ : W),
        tailSeg = dl.remInsts ∧ dl.exitAbs = a₂ ∧ G₁ ≤ G₂ ∧ G₂.objs = G₁.objs ∧
        dl.Valid structs P b r base G₂ s₁ w₁ hs' fr₁ env' blk)
    (h_segs : ∀ {a₁ a₂ : Abs} {st : Statement} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      stmtNonWalkOk B P fns b r a₁ st [i] structs zeroRet = some a₂ → Inv G₁ s₁ base P b r fr₁ env a₁ → AtStmt fr₁ blk st →
      StRel G₁ s₁ w₁ hs → G₁.req0 = G.req0 →
      Sim P (specHost regionLen creations) I base b r rest G₁ s₁ w₁ fr₁ a₂ 1 (.cont env' hs'))
    (h_segs2 : ∀ {a₁ a₂ : Abs} {st : Statement} {i2 : HStmt} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      stmtNonWalkOk B P fns b r a₁ st [i, i2] structs zeroRet = some a₂ → Inv G₁ s₁ base P b r fr₁ env a₁ → AtStmt fr₁ blk st →
      StRel G₁ s₁ w₁ hs →
      hs' = hs ∧
        ((∃ h2 : HeadOp2, h2.inst = i2 ∧ h2.st = st ∧ h2.preExit = a₁ ∧ h2.postExit = a₂ ∧
            h2.Valid P b r fr₁ env' ∧ Inv G₁ s₁ base P b r fr₁ env' h2.midAbs) ∨
          (∃ s2 : HeadSlot2, s2.inst = i2 ∧ s2.st = st ∧ s2.preExit = a₁ ∧ s2.postExit = a₂ ∧
            s2.Valid P b r fr₁ env' ∧ Inv G₁ s₁ base P b r fr₁ env' s2.midAbs) ∨
          (∃ o2 : HeadObj2, o2.inst = i2 ∧ o2.st = st ∧ o2.preExit = a₁ ∧ o2.postExit = a₂ ∧
            o2.Valid structs P b r G₁ s₁ fr₁ env' ∧ Inv G₁ s₁ base P b r fr₁ env' o2.midAbs)))
    (h_tail : ∀ stg : SplitStage, head = .nil → tail = .split stg → stg.tailInst2? = none →
      segs.flatMap (·.2) = [] → i = stg.tailInst → is = [] →
      (∀ G₁ s₁ w₁ fr₁, Inv G₁ s₁ base P b r fr₁ env stg.preExit → AtStmt fr₁ blk stg.splitStmt →
        StRel G₁ s₁ w₁ hs → o = .cont env' hs' ∧ Inv G₁ s₁ base P b r fr₁ env' stg.preExit ∧
          StRel G₁ s₁ w₁ hs' ∧
          (∀ dest, stepTerm I env' hs' stg.bU.term = .goto dest →
            SplitTarget P (specHost regionLen creations) I base b r rest G₁ s₁ w₁ fr₁ env' stg dest) ∧
          (∀ vals, stepTerm I env' hs' stg.bU.term ≠ .ret vals) ∧
          (∀ out, stepTerm I env' hs' stg.bU.term ≠ .halt out)))
    (h_tail2 : ∀ stg : SplitStage, ∀ i2 : HStmt, head = .nil → tail = .split stg →
      stg.tailInst2? = some i2 → segs.flatMap (·.2) = [] → i = stg.tailInst → is = [i2] →
      (∀ G₁ s₁ w₁ fr₁, Inv G₁ s₁ base P b r fr₁ env stg.preExit → AtStmt fr₁ blk stg.splitStmt →
        StRel G₁ s₁ w₁ hs → hs' = hs ∧
          ∃ sp2 : HeadSplit2, sp2.stg = stg ∧ sp2.inst = i2 ∧ sp2.Valid P b r fr₁ env' ∧
            Inv G₁ s₁ base P b r fr₁ env' stg.preExit))
    (h_tag : ∀ tv ty u op vs, head = .nil → tail = .enumTag tv ty u op vs →
      i = ⟨[(tv, ty)], .enumTag (.var u)⟩ → is = [] →
      (∀ G₁ s₁ w₁ fr₁, Inv G₁ s₁ base P b r fr₁ env a' → StRel G₁ s₁ w₁ hs →
        o = .cont env' hs' ∧ hs' = hs ∧ Inv G₁ s₁ base P b r fr₁ env' a' ∧
          ∀ tb tag hfs, env'[u]? = some (.agg [.int tb tag, .agg hfs]) → env'[tv]? = some (.int tb tag)))
    (ih : BodyMotive B structs zeroRet P fns regionLen creations I env' is hs' o)
    (hq : ∀ out, o = .halt out → QuietB rest) :
    BodyPost P (specHost regionLen creations) I base b r blk tail rest G s w fr a' (segsStepCount segs head) o := by
  have hl : head.Plain → SegsLeft B structs zeroRet P fns b r blk (segsAtStmt0 fr head) segs tail a a' :=
    fun hne => ⟨hok, hal, fun stg ht => by rw [segsAtStmt0_add hne]; exact htail stg ht, htag⟩
  cases head with
  | div hd =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hst
    obtain ⟨_, rfl, _, _⟩ := hbi
    exact ih.afterStmt (h_head hd rfl rfl hrel) (by rw [tailInsts_div]) (hl trivial) hb hbd hq
  | op2 h2 =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hst
    obtain ⟨_, rfl, _, _⟩ := hbi
    exact ih.afterStmt (h_head2 h2 rfl rfl hrel) (by rw [tailInsts_op2]) (hl trivial) hb hbd hq
  | slot2 s2 =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hst
    obtain ⟨_, rfl, _, _⟩ := hbi
    exact ih.afterStmt (h_headS2 s2 rfl rfl hrel) (by rw [tailInsts_slot2]) (hl trivial) hb hbd hq
  | obj2 o2 =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hst
    obtain ⟨_, rfl, _, _⟩ := hbi
    exact ih.afterStmt (h_headO2 o2 rfl rfl hrel) (by rw [tailInsts_obj2]) (hl trivial) hb hbd hq
  | split2 sp2 =>
    obtain ⟨rfl, rfl⟩ := hsp2 sp2 rfl
    obtain ⟨rfl, rfl⟩ := List.cons.inj hst
    obtain ⟨hval, hinv, hat⟩ := hbi
    obtain ⟨_, rfl, -⟩ := htail sp2.stg rfl
    obtain ⟨rfl, hrel', hinv', hgt, hret, hhalt⟩ := h_headSp2 sp2 rfl rfl rfl hval hinv hat hrel
    exact ⟨G, s, w, fr, W.le_refl G, CellsKeep.refl base s G, .refl _ _ _, rfl, rfl, hinv', hrel',
      (fun stg' hts => by cases hts; exact ⟨hat, hgt, hret, hhalt⟩), (fun _ _ _ _ _ hts => by cases hts)⟩
  | stateWalk sw =>
    obtain ⟨hB, hmy, rfl, hval⟩ := hbi
    cases hrem : sw.remInsts with
    | nil => exact absurd hrem hval.1
    | cons j rem' =>
      simp only [bodyHeadInsts, hrem, List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      exact ih.afterWalk (h_walk hB hmy hrem hval hrel rfl) (by rw [tailInsts_stateWalk]) (hl trivial) hb hbd hq
  | dynLit dl =>
    subst hbi
    cases hrem : dl.remInsts with
    | nil => exact absurd hrem (HeadDynLit.remInsts_ne_nil dl)
    | cons j rem' =>
      simp only [bodyHeadInsts, hrem, List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      exact ih.afterDynLit (h_dynLit hrem hrel) (by rw [tailInsts_dynLit]) (hl trivial) hb hbd hq
  | nil =>
    replace hl := hl trivial
    dsimp only [bodyHeadInsts] at hst
    cases hfm : segs.flatMap (·.2) with
    | nil =>
      rw [hfm, List.nil_append] at hst
      cases tail with
      | none => cases hst
      | split stg =>
        obtain ⟨hokS, rfl, hsp⟩ := htail stg rfl
        obtain ⟨rfl, rfl⟩ := List.cons.inj hst
        rw [segsStepCount_nil, ← Nat.add_zero segs.length]
        refine Sim.bind_post (segs0_run (segs_nil hfm.symm) hok hal hb hbi hrel) ?_
        intro G₁ s₁ w₁ fr₁ hG₁ _ _ hb₁ hn₁ hinv₁ hrel₁
        replace hb : b.blocks[fr₁.block]? = some blk := by rw [hb₁]; exact hb
        have hat₁ : AtStmt fr₁ blk stg.splitStmt := hinv₁.atStmt hb (by rw [hn₁]; exact hsp)
        cases hi2 : stg.tailInst2? with
        | none =>
          obtain ⟨rfl, hinv₁', hrel', hgt, hret, hhalt⟩ :=
            h_tail stg rfl rfl hi2 hfm rfl (by rw [hi2]; rfl) G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁
          exact ⟨G₁, s₁, w₁, fr₁, W.le_refl G₁, CellsKeep.refl base s₁ G₁, .refl _ _ _, rfl, rfl, hinv₁', hrel',
            (fun stg' hts => by cases hts; exact ⟨hat₁, hgt, hret, hhalt⟩), (fun _ _ _ _ _ hts => by cases hts)⟩
        | some i2 =>
          obtain ⟨rfl, sp2, rfl, rfl, hval2, hinv₁'⟩ :=
            h_tail2 stg i2 rfl rfl hi2 hfm rfl (by rw [hi2]; rfl) G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁
          exact ih.afterSplit1 (by rw [hi2]; rfl) hokS hval2 hinv₁' hat₁ hb hrel₁ (HeapRoom.mono hbd hG₁) hq
      | enumTag tv ty u op vs =>
        simp only [tailInsts, List.cons.injEq] at hst
        obtain ⟨rfl, rfl⟩ := hst
        rw [segsStepCount_nil, ← Nat.add_zero segs.length]
        refine Sim.bind_post (segs0_run (segs_nil hfm.symm) hok hal hb hbi hrel) ?_
        intro G₁ s₁ w₁ fr₁ hG₁ _ _ hb₁ hn₁ hinv₁ hrel₁
        obtain ⟨rfl, rfl, hinv₁', htag'⟩ := h_tag tv ty u op vs rfl rfl rfl rfl G₁ s₁ w₁ fr₁ hinv₁ hrel₁
        exact ⟨G₁, s₁, w₁, fr₁, W.le_refl G₁, CellsKeep.refl base s₁ G₁, .refl _ _ _, rfl, rfl, hinv₁', hrel₁,
          (fun _ h => by cases h), (fun _ _ _ _ _ h => by cases h; exact htag')⟩
    | cons i' is' =>
      rw [hfm, List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      obtain ⟨pre, st, tailSeg, post, rfl, hpre, his⟩ := segs_split hfm.symm
      obtain ⟨a₁, a₂, hp1, halp, hstm, hp2, hlq⟩ := hl.split
      rw [segsStepCount_nil, show (pre ++ (st, i :: tailSeg) :: post).length = pre.length + (1 + post.length) by
        simp only [List.length_append, List.length_cons]; omega]
      refine Sim.bind_post (segs0_run hpre hp1 halp hb hbi hrel) ?_
      intro G₁ s₁ w₁ fr₁ hG₁ _ _ hb₁ hn₁ hinv₁ hrel₁
      replace hb : b.blocks[fr₁.block]? = some blk := by rw [hb₁]; exact hb
      replace hlq : SegsLeft B structs zeroRet P fns b r blk (fr₁.stmt + 1) post tail a₂ a' := by rw [hn₁]; exact hlq
      have hbd₁ : HeapRoom B r G₁ := HeapRoom.mono hbd hG₁
      have hat₁ : AtStmt fr₁ blk st := hinv₁.atStmt hb (by rw [hn₁]; exact hstm)
      rcases stmtOkB_nonempty hp2 with ⟨rfl, hnw1⟩ | ⟨i2, rfl, hnw2⟩ | hspw | hdl
      · exact ih.afterStmt (h_segs hnw1 hinv₁ hat₁ hrel₁ hG₁.2.2.2.2.1) (by rw [his]; rfl) hlq hb hbd₁ hq
      · obtain ⟨rfl, hmid⟩ := h_segs2 hnw2 hinv₁ hat₁ hrel₁
        obtain ⟨head, hne, hins, hat0, hcount, hbi', hrel'⟩ := midHead (B := B) (fns := fns) hat₁ hmid
        rw [← hcount]
        exact ih.goOn hne (by rw [hins, his]; rfl) (by rw [hat0]; exact hlq) hb hbi' (hrel' _ _ hrel₁) hbd₁ hq
      · obtain ⟨frW, sw, hstW, hbW, hnW, hBW, hmyW, hremW, rfl, hvalW⟩ :=
          statePath_start (regionLen := regionLen) (creations := creations) (I := I) (w := w₁) (rest := rest)
            hspw hinv₁ hat₁
        refine BodyPost.preSteps (W.le_refl G₁) (CellsKeep.refl base s₁ G₁) hstW hbW hnW ?_
        exact ih.afterWalk (h_walk hBW hmyW hremW hvalW hrel₁ hG₁.2.2.2.2.1) (by rw [his, List.append_assoc])
          (by rw [hnW]; exact hlq) (by rw [hbW]; exact hb) hbd₁ hq
      · obtain ⟨dl, G₂, htailEq, hexit, hG₂, hObjs₂, hval⟩ := h_dynLitStart hdl hinv₁ hat₁ hrel₁ hG₁.2.2.2.2.1
        refine BodyPost.preSteps hG₂
          ⟨Nat.le_refl _, fun _ _ _ => rfl, fun e he _ => ⟨e, hObjs₂ ▸ he, rfl⟩, fun _ _ x hx => ⟨x, hx⟩⟩
          (.refl _ _ _) rfl rfl ?_
        exact ih.goOn (head := .dynLit dl) trivial
          (by simp only [bodyHeadInsts, ← htailEq, his, List.append_assoc])
          (by rw [segsAtStmt0]; exact hlq) hb hexit hval (hbd₁.mono hG₂) hq

/-- The first instruction of a block's rest halts: a split's never does, nor a statement's first of two. -/
theorem body_split_halt {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {b : Body} {r : FnRec}
    {blk : Block} {head : BodyHead} {segs : List (Statement × List HStmt)} {tail : BodyTail} {a a' : Abs}
    {base : Nat} {G : W} {s : InterpState} {w : World} {fr : Frame} {rest : List Frame} {out : Fe.Sonatina.H.Outcome}
    {i : HStmt} {is : List HStmt}
    (hst : i :: is = bodyHeadInsts head (segs.flatMap (·.2) ++ tailInsts head tail))
    (hok : segsOkB B structs P fns b r a segs zeroRet = some a')
    (hal : ∀ j st, (segs.map (·.1))[j]? = some st → blk.statements[segsAtStmt0 fr head + j]? = some st)
    (htail : ∀ stg, tail = .split stg → SplitStageOk P b r stg ∧ stg.preExit = a' ∧
      blk.statements[fr.stmt + segsStepCount segs head]? = some stg.splitStmt)
    (htag : ∀ tv ty u op vs, tail = .enumTag tv ty u op vs → tv ∉ a'.dU ∧ a'.cls op = some (.enum vs) ∧ r.val op = some (.var u))
    (hsp2 : ∀ sp2, head = .split2 sp2 → segs = [] ∧ tail = .split sp2.stg)
    (hb : b.blocks[fr.block]? = some blk)
    (hbi : segsBaseInv B structs P fns b r blk G s base fr env a head)
    (hrel : segsRel structs P b r blk G s w hs base fr env head)
    (h_head : ∀ hd : HeadDiv, head = .div hd → i = hd.inst → StRel G s w hs →
      Sim P (specHost regionLen creations) I base b r rest G s w fr hd.postExit 1 (.halt out))
    (h_head2 : ∀ h2 : HeadOp2, head = .op2 h2 → i = h2.inst → StRel G s w hs →
      Sim P (specHost regionLen creations) I base b r rest G s w fr h2.postExit 1 (.halt out))
    (h_headS2 : ∀ s2 : HeadSlot2, head = .slot2 s2 → i = s2.inst → StRel G s w hs →
      Sim P (specHost regionLen creations) I base b r rest G s w fr s2.postExit 1 (.halt out))
    (h_headO2 : ∀ o2 : HeadObj2, head = .obj2 o2 → i = o2.inst → StRel G s w hs →
      Sim P (specHost regionLen creations) I base b r rest G s w fr o2.postExit 1 (.halt out))
    (h_headSp2 : ∀ sp2 : HeadSplit2, head = .split2 sp2 → i = sp2.inst →
      sp2.Valid P b r fr env → Inv G s base P b r fr env sp2.stg.preExit → AtStmt fr blk sp2.stg.splitStmt →
      StRel G s w hs → False)
    (h_walk : ∀ {sw : HeadStateWalk} {rem' : List HStmt} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      sw.B = B → sw.myBudget = budgetOf B r.symbol → sw.remInsts = i :: rem' →
      sw.Valid P fns b r blk G₁ s₁ base fr₁ env → StRel G₁ s₁ w₁ hs → G₁.req0 = G.req0 →
      ∃ e, (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr₁ :: rest⟩ s₁ w₁ m s' w' ∧
        StepExits P (specHost regionLen creations) I m s' w' e) ∧ OutMatches out e)
    (h_dynLit : ∀ {dl : DynString.HeadDynLit} {rem' : List HStmt},
      dl.remInsts = i :: rem' → dl.Valid structs P b r base G s w hs fr env blk →
      ∃ e, (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s' w' ∧
        StepExits P (specHost regionLen creations) I m s' w' e) ∧ OutMatches out e)
    (h_dynLitStart : ∀ {a₁ a₂ : Abs} {st : Statement} {tailSeg : List HStmt}
        {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      DynString.dynStringLitStmtOk B (budgetOf B r.symbol) structs P b r a₁ st (i :: tailSeg) = some a₂ →
      Inv G₁ s₁ base P b r fr₁ env a₁ → AtStmt fr₁ blk st → StRel G₁ s₁ w₁ hs → G₁.req0 = G.req0 → False)
    (h_segs : ∀ {a₁ a₂ : Abs} {st : Statement} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      stmtNonWalkOk B P fns b r a₁ st [i] structs zeroRet = some a₂ → Inv G₁ s₁ base P b r fr₁ env a₁ → AtStmt fr₁ blk st →
      StRel G₁ s₁ w₁ hs → G₁.req0 = G.req0 →
      Sim P (specHost regionLen creations) I base b r rest G₁ s₁ w₁ fr₁ a₂ 1 (.halt out))
    (h_segs2 : ∀ {a₁ a₂ : Abs} {st : Statement} {i2 : HStmt} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      stmtNonWalkOk B P fns b r a₁ st [i, i2] structs zeroRet = some a₂ → Inv G₁ s₁ base P b r fr₁ env a₁ →
      StRel G₁ s₁ w₁ hs → False)
    (h_tail : ∀ stg : SplitStage, head = .nil → tail = .split stg → stg.tailInst2? = none → i = stg.tailInst →
      ∀ G₁ s₁ w₁ fr₁, Inv G₁ s₁ base P b r fr₁ env stg.preExit → AtStmt fr₁ blk stg.splitStmt →
        StRel G₁ s₁ w₁ hs → False)
    (h_tail2 : ∀ stg : SplitStage, ∀ i2 : HStmt, head = .nil → tail = .split stg →
      stg.tailInst2? = some i2 → i = stg.tailInst →
      ∀ G₁ s₁ w₁ fr₁, Inv G₁ s₁ base P b r fr₁ env stg.preExit → AtStmt fr₁ blk stg.splitStmt →
        StRel G₁ s₁ w₁ hs → False)
    (h_tag : ∀ tv ty u op vs, head = .nil → tail = .enumTag tv ty u op vs → i = ⟨[(tv, ty)], .enumTag (.var u)⟩ →
      ∀ G₁ s₁ fr₁, Inv G₁ s₁ base P b r fr₁ env a' → False) :
    BodyPost P (specHost regionLen creations) I base b r blk tail rest G s w fr a' (segsStepCount segs head) (.halt out) := by
  cases head with
  | div hd => exact BodyPost.halt (h_head hd rfl (List.cons.inj hst).1 hrel)
  | op2 h2 => exact BodyPost.halt (h_head2 h2 rfl (List.cons.inj hst).1 hrel)
  | slot2 s2 => exact BodyPost.halt (h_headS2 s2 rfl (List.cons.inj hst).1 hrel)
  | obj2 o2 => exact BodyPost.halt (h_headO2 o2 rfl (List.cons.inj hst).1 hrel)
  | split2 sp2 =>
    obtain ⟨rfl, rfl⟩ := hsp2 sp2 rfl
    exact (h_headSp2 sp2 rfl (List.cons.inj hst).1 hbi.1 hbi.2.1 hbi.2.2 hrel).elim
  | stateWalk sw =>
    obtain ⟨hB, hmy, _, hval⟩ := hbi
    cases hrem : sw.remInsts with
    | nil => exact absurd hrem hval.1
    | cons j rem' =>
      simp only [bodyHeadInsts, hrem, List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      exact h_walk hB hmy hrem hval hrel rfl
  | dynLit dl =>
    cases hrem : dl.remInsts with
    | nil => exact absurd hrem (HeadDynLit.remInsts_ne_nil dl)
    | cons j rem' =>
      simp only [bodyHeadInsts, hrem, List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      exact h_dynLit hrem hrel
  | nil =>
    dsimp only [bodyHeadInsts] at hst
    cases hfm : segs.flatMap (·.2) with
    | nil =>
      rw [hfm, List.nil_append] at hst
      cases tail with
      | none => cases hst
      | split stg =>
        obtain ⟨_, rfl, hsp⟩ := htail stg rfl
        obtain ⟨rfl, rfl⟩ := List.cons.inj hst
        obtain ⟨G₁, s₁, w₁, fr₁, _, _, _, hb₁, hn₁, hinv₁, hrel₁⟩ :=
          segs0_run (regionLen := regionLen) (creations := creations) (I := I) (rest := rest) (segs_nil hfm.symm) hok hal hb hbi
            hrel
        have hat₁ : AtStmt fr₁ blk stg.splitStmt := hinv₁.atStmt (hb₁ ▸ hb) (hn₁ ▸ hsp)
        cases hi2 : stg.tailInst2? with
        | none => exact (h_tail stg rfl rfl hi2 rfl G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁).elim
        | some i2 => exact (h_tail2 stg i2 rfl rfl hi2 rfl G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁).elim
      | enumTag tv ty u op vs =>
        simp only [tailInsts, List.cons.injEq] at hst
        obtain ⟨rfl, rfl⟩ := hst
        obtain ⟨G₁, s₁, w₁, fr₁, _, _, _, _, _, hinv₁, _⟩ :=
          segs0_run (regionLen := regionLen) (creations := creations) (I := I) (rest := rest) (segs_nil hfm.symm) hok hal hb hbi
            hrel
        exact (h_tag tv ty u op vs rfl rfl rfl G₁ s₁ fr₁ hinv₁).elim
    | cons i' is' =>
      rw [hfm, List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      obtain ⟨pre, st, tailSeg, post, rfl, hpre, his⟩ := segs_split hfm.symm
      obtain ⟨a₁, a₂, hp1, hp2, -⟩ := segsOk_append hok
      obtain ⟨halp, hstm, -⟩ := alignedAt_split hal
      rw [segsStepCount_nil, show (pre ++ (st, i :: tailSeg) :: post).length = pre.length + (1 + post.length) by
        simp only [List.length_append, List.length_cons]; omega]
      refine Sim.bind_post (segs0_run hpre hp1 halp hb hbi hrel) ?_
      intro G₁ s₁ w₁ fr₁ hG₁ _ _ hb₁ hn₁ hinv₁ hrel₁
      have hat₁ : AtStmt fr₁ blk st := hinv₁.atStmt (hb₁ ▸ hb) (hn₁ ▸ hstm)
      rcases stmtOkB_nonempty hp2 with ⟨rfl, hnw1⟩ | ⟨i2, rfl, hnw2⟩ | hspw | hdl
      · exact BodyPost.halt (h_segs hnw1 hinv₁ hat₁ hrel₁ hG₁.2.2.2.2.1)
      · exact (h_segs2 hnw2 hinv₁ hrel₁).elim
      · obtain ⟨frW, sw, hstW, hbW, hnW, hBW, hmyW, hremW, _, hvalW⟩ :=
          statePath_start (regionLen := regionLen) (creations := creations) (I := I) (w := w₁) (rest := rest)
            hspw hinv₁ hat₁
        refine BodyPost.preSteps (W.le_refl G₁) (CellsKeep.refl base s₁ G₁) hstW hbW hnW ?_
        exact h_walk hBW hmyW hremW hvalW hrel₁ hG₁.2.2.2.2.1
      · exact (h_dynLitStart hdl hinv₁ hat₁ hrel₁ hG₁.2.2.2.2.1).elim

/-! ## The run of a block's statements

One theorem for each way `ExecBody` goes on: no statement left, an instruction (`InstRun`: a step, an allocation, an
exit, `ub`, the heap budget's end), a call.  The callee's simulation is the induction's hypothesis (`FuncMotive`). -/

section Body

variable {B : Budgets} {S : HSection} {env env' : HEnv} {i : HStmt} {is : List HStmt}
  {hs hs' : Fe.Sonatina.H.State} {o : BOut} {out : Fe.Sonatina.H.Outcome} {callee : String}
  {ops : List Fe.Sonatina.Operand} {vs vals : List Fe.Sonatina.H.Val}

/-- No instruction left: the statements left are those no instruction carries. -/
theorem BodyMotive.nil {structs : List (String × List Fe.Sonatina.Ty)} {zeroRet : List String} :
    BodyMotive B structs zeroRet P fns regionLen creations I env [] hs (.cont env hs) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro b r blk head segs tail a a' base G s w fr rest hst hok hal _ _ _ hb hbi hrel _ _
  cases head with
  | stateWalk sw => exact absurd (List.append_eq_nil_iff.mp hst.symm).1 hbi.2.2.2.1
  | dynLit dl => exact absurd (List.append_eq_nil_iff.mp hst.symm).1 (HeadDynLit.remInsts_ne_nil dl)
  | nil =>
    cases tail with
    | split stg => exact absurd (List.append_eq_nil_iff.mp hst.symm).2 stg.tailInsts_ne_nil
    | enumTag _ _ _ _ _ => simp [bodyHeadInsts, tailInsts] at hst
    | none =>
      simp only [bodyHeadInsts, tailInsts, List.append_nil] at hst
      exact BodyPost.ofSim (segs0_run (segs_nil hst) hok hal hb hbi hrel)
  | _ => cases hst

/-- An instruction other than a call that goes on, then the rest of the block. -/
theorem BodyMotive.inst {zeroRet : List String} (hrun : InstRun S I env hs i (.cont env' hs'))
    (ih : BodyMotive B S.module.structs zeroRet P fns regionLen creations I env' is hs' o) :
    BodyMotive B S.module.structs zeroRet P fns regionLen creations I env (i :: is) hs o := by
  refine ⟨nofun, ?_⟩
  intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail htag hsp2 hb hbi hrel hbd hq
  exact body_split_cont hst hok hal htail htag hsp2 hb hbi hrel hbd
    (fun hd hh heqi hrel' => by subst hh heqi; exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel' hrun)
    (fun h2 hh heqi hrel' => by subst hh heqi; exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel' hrun)
    (fun s2 hh heqi hrel' => by subst hh heqi; exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel' hrun)
    (fun o2 hh heqi hrel' => by subst hh heqi; exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel' hrun)
    (fun sp2 _ heqi his hval hinv hat hrel' => by
      subst heqi; exact ⟨ih.1 his, (HeadSplit2.step hinv hval hat hrel' hrun).2 env' hs' rfl⟩)
    (fun hBW hmyW hremW hvalW hrel₁ _ => by
      rw [← hmyW, ← hBW]; exact HeadStateWalk.stepInst hremW hvalW hrel₁ hrun)
    (fun hrem hval => DynString.HeadDynLit.step hrem hval hrun)
    (fun hdl hinv₁ hat₁ hrel₁ hreq₁ => by
      obtain ⟨dl, G₂, env₂, hs₂, ho, htailEq, hexit, hG₂, hObjs₂, hval⟩ :=
        DynString.dynStringLit_start hdl hinv₁ hat₁ hrel₁ hrun (fun hpos => hreq₁ ▸ hbd hpos)
      cases ho
      exact ⟨dl, G₂, htailEq, hexit, hG₂, hObjs₂, hval⟩)
    (fun h1 hinv₁ hat hrel₁ _ => stmt1_sound h1 hinv₁ hat hrel₁ hrun)
    (fun h1 hinv₁ _ hrel₁ => stmt2_cont h1 hinv₁ hrel₁ hrun)
    (fun stg _ ht ht2 _ heqi his G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ => by
      subst heqi
      obtain ⟨hrel', hinv', hgt⟩ := (splitTail_step (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁ hrun).2 env' hs' rfl
      exact ⟨ih.1 his, hinv', hrel', hgt⟩)
    (fun stg i2 _ ht hi2 _ heqi _ G₁ s₁ w₁ fr₁ hinv₁ _ _ => by
      subst heqi; exact splitCheckIndex2_cont (htail stg ht).1 hi2 hinv₁ hrun)
    (fun tv ty u op vs _ ht heqi his G₁ s₁ w₁ fr₁ hinv₁ _ => by
      subst heqi
      obtain ⟨htv, hcls, hval⟩ := htag tv ty u op vs ht
      exact ⟨ih.1 his, enumTag_inst_step htv hcls hval hinv₁ hrun⟩)
    ih hq

/-- An instruction other than a call that halts. -/
theorem BodyMotive.instHalt {zeroRet : List String} (hrun : InstRun S I env hs i (.halt out)) :
    BodyMotive B S.module.structs zeroRet P fns regionLen creations I env (i :: is) hs (.halt out) := by
  refine ⟨nofun, ?_⟩
  intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail htag hsp2 hb hbi hrel hbd _
  exact body_split_halt hst hok hal htail htag hsp2 hb hbi hrel
    (fun hd hh heqi hrel' => by subst hh heqi; exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel' hrun)
    (fun h2 hh heqi hrel' => by subst hh heqi; exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel' hrun)
    (fun s2 hh heqi hrel' => by subst hh heqi; exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel' hrun)
    (fun o2 hh heqi hrel' => by subst hh heqi; exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel' hrun)
    (fun sp2 _ heqi hval hinv hat hrel' => by
      subst heqi
      exact (HeadSplit2.step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel' hrun).1 _ rfl)
    (fun _ _ hremW hvalW hrel₁ _ => by
      cases HeadStateWalk.stepInst hremW hvalW hrel₁ hrun with
      | done _ hsim => exact hsim)
    (fun hrem hval => by
      cases DynString.HeadDynLit.step (regionLen := regionLen) (creations := creations) (rest := rest)
          hrem hval hrun with
      | done hsim => exact hsim)
    (fun hdl hinv₁ hat₁ hrel₁ hreq₁ => by
      obtain ⟨_, _, _, _, ho, -⟩ :=
        DynString.dynStringLit_start hdl hinv₁ hat₁ hrel₁ hrun (fun hpos => hreq₁ ▸ hbd hpos)
      cases ho)
    (fun h1 hinv₁ hat hrel₁ _ => stmt1_sound h1 hinv₁ hat hrel₁ hrun)
    (fun h1 hinv₁ hrel₁ => stmt2_noHalt h1 hinv₁ hrel₁ hrun)
    (fun stg _ ht ht2 heqi G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ => by
      subst heqi
      exact (splitTail_step (host := specHost regionLen creations) (rest := rest) (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁
        hrun).1 _ rfl)
    (fun stg i2 _ ht hi2 heqi _ _ _ _ _ _ _ => by subst heqi; exact splitCheckIndex2_noHalt (htail stg ht).1 hi2 hrun)
    (fun tv ty u op vs _ ht heqi G₁ s₁ fr₁ hinv₁ => by
      subst heqi
      obtain ⟨_, hcls, hval⟩ := htag tv ty u op vs ht
      exact enumTag_inst_noHalt hcls hval hinv₁ hrun)

/-- A call that returns, then the rest of the block.  A call stands at the first instruction of a statement, or inside
    a place walk (`StorageMap::locate`). -/
theorem BodyMotive.call (hall : checkFnsB B P S.module fns = true) (hsi : i.inst = .base (.call callee ops))
    (ha : ops.mapM (evalOp env) = some vs) (hcall : ExecFunc S I callee vs hs (.ret vals hs'))
    (hbv : bindVals S.module.structs env i.dsts vals = some env')
    (ihc : FuncMotive B P S fns regionLen creations I callee vs hs (.ret vals hs'))
    (ih : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env' is hs' o) :
    BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env (i :: is) hs o := by
  refine ⟨nofun, ?_⟩
  intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail htag hsp2 hb hbi hrel hbd hq
  exact body_split_cont hst hok hal htail htag hsp2 hb hbi hrel hbd
    (fun hd _ heqi _ => absurd hsi (by rw [heqi]; nofun))
    (fun h2 _ heqi _ => absurd hsi (by rw [heqi]; cases h2 <;> nofun))
    (fun s2 _ heqi _ => absurd hsi (by rw [heqi]; exact s2.inst_noCall _ _))
    (fun o2 _ heqi _ => absurd hsi (by rw [heqi]; nofun))
    (fun sp2 _ heqi _ _ _ _ _ => absurd hsi (by rw [heqi]; nofun))
    (fun hBW hmyW hremW hvalW hrel₁ hreq₁ => by
      have hle := HeadStateWalk.call_facts hremW hsi hvalW
      rw [← hmyW, ← hBW]
      refine HeadStateWalk.stepCall hremW hsi ha hcall hbv ?_ hvalW
      rw [hBW, hmyW] at hle
      rw [hBW]
      exact calleeRetB (fun _ => rfl) hall ihc hrel₁ (HeapRoom.callee hbd hreq₁ hvalW.2.2.2.1 hle))
    (fun hrem _ => absurd hsi (HeadDynLit.remInsts_head_noCall hrem _ _))
    (fun hdl _ _ _ _ => absurd hsi (dynStringLitStmtOk_first_noCall hdl))
    (fun h1 hinv₁ hat hrel₁ hreq₁ =>
      have hc := stmt1_call h1 hsi
      call_soundBZ hc hinv₁ hat hsi ha
        (calleeRetBZ id hall ihc hrel₁ (HeapRoom.callee hbd hreq₁ hinv₁.spent (callOkBZ_spec hc hsi).1)) hbv)
    (fun h1 _ _ _ => absurd hsi (stmt2_noCall h1))
    (fun stg _ _ _ _ heqi _ _ _ _ _ _ _ _ => absurd hsi (by rw [heqi]; exact stg.tailInst_noCall _ _))
    (fun stg _ _ _ _ _ heqi _ _ _ _ _ _ _ _ => absurd hsi (by rw [heqi]; exact stg.tailInst_noCall _ _))
    (fun _ _ _ _ _ _ _ heqi _ _ _ _ _ _ _ => absurd hsi (by rw [heqi]; nofun))
    ih hq

/-- A call whose callee halts. -/
theorem BodyMotive.callHalt (hall : checkFnsB B P S.module fns = true) (hsi : i.inst = .base (.call callee ops))
    (ha : ops.mapM (evalOp env) = some vs) (hcall : ExecFunc S I callee vs hs (.halt out))
    (ihc : FuncMotive B P S fns regionLen creations I callee vs hs (.halt out)) :
    BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env (i :: is) hs (.halt out) := by
  refine ⟨nofun, ?_⟩
  intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail htag hsp2 hb hbi hrel hbd hq
  exact body_split_halt hst hok hal htail htag hsp2 hb hbi hrel
    (fun hd _ heqi _ => absurd hsi (by rw [heqi]; nofun))
    (fun h2 _ heqi _ => absurd hsi (by rw [heqi]; cases h2 <;> nofun))
    (fun s2 _ heqi _ => absurd hsi (by rw [heqi]; exact s2.inst_noCall _ _))
    (fun o2 _ heqi _ => absurd hsi (by rw [heqi]; nofun))
    (fun sp2 _ heqi _ _ _ _ => absurd hsi (by rw [heqi]; nofun))
    (fun hBW hmyW hremW hvalW hrel₁ hreq₁ => by
      have hle := HeadStateWalk.call_facts hremW hsi hvalW
      rw [hBW, hmyW] at hle
      exact HeadStateWalk.stepCallHalt hremW hsi ha hcall
        (calleeHaltB (fun _ => rfl) hall ihc hrel₁ (HeapRoom.callee hbd hreq₁ hvalW.2.2.2.1 hle)) (hq _ rfl) hvalW)
    (fun hrem _ => absurd hsi (HeadDynLit.remInsts_head_noCall hrem _ _))
    (fun hdl _ _ _ _ => absurd hsi (dynStringLitStmtOk_first_noCall hdl))
    (fun h1 hinv₁ hat hrel₁ hreq₁ =>
      have hc := stmt1_call h1 hsi
      callHalt_soundBZ hc hinv₁ hat hsi ha
        (calleeHaltB id hall ihc hrel₁ (HeapRoom.callee hbd hreq₁ hinv₁.spent (callOkBZ_spec hc hsi).1)) (hq _ rfl))
    (fun h1 _ _ => absurd hsi (stmt2_noCall h1))
    (fun stg _ _ _ heqi _ _ _ _ _ _ _ => absurd hsi (by rw [heqi]; exact stg.tailInst_noCall _ _))
    (fun stg _ _ _ _ heqi _ _ _ _ _ _ _ => absurd hsi (by rw [heqi]; exact stg.tailInst_noCall _ _))
    (fun _ _ _ _ _ _ _ heqi _ _ _ _ => absurd hsi (by rw [heqi]; nofun))

end Body

end Fe.Link2
