import Fe.Sonatina.Link2.FuncCheck

/-!
# `funcSim`: one U function simulates one normalized body (`s4/link2/POC-PLAN.md` §3.1, tips T2c, T4c7)

`funcSim`: every H run of a function `checkFn` accepts (`Link2/FuncCheck.lean`), on U values `ArgsRel` relates to a
spec call's arguments, from a state `StRel` relates to the spec's, is matched by the spec: a return by the call's return
(`ReturnsTo`) of a related value with `StRel` kept, in a ghost world as large and cells that keep the caller's
(`CellsKeep`), a halt by an exit of the call (`ExitsWith`) it matches (`OutMatches`: never `ub`, never `exhausted`).
The caller's frames `rest` are any: the call's steps run above them; a halt asks them to be quiet (`Quiet`), as
`ReturnWord`'s unwind through them needs.

It is proved by mutual induction on H's derivations (`ExecFunc.rec`, in `funcSim_all`): a callee's run is a part of its
caller's, so the induction gives the callee's simulation at each call (C1), whatever calls whom among the records,
recursion included; a run that does not end has no derivation and nothing to simulate.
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
theorem stmtOkB_nonempty {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)}
    {i : HStmt} {tail : List HStmt}
    (hok : stmtOkB B P fns b r a st (i :: tail) structs = some a') :
    (tail = [] ∧ stmtNonWalkOk B P fns b r a st [i] structs = some a') ∨
    (∃ i2, tail = [i2] ∧ stmtNonWalkOk B P fns b r a st [i, i2] structs = some a') ∨
    statePathOk B (budgetOf B r.symbol) P fns b r a st (i :: tail) = some a' := by
  unfold stmtOkB at hok
  cases hnw : stmtNonWalkOk B P fns b r a st (i :: tail) structs with
  | none =>
    rw [hnw] at hok; exact .inr (.inr hok)
  | some a₁ =>
    rw [hnw] at hok; cases hok
    cases tail with
    | nil => exact .inl ⟨rfl, hnw⟩
    | cons i2 rest =>
      cases rest with
      | nil => exact .inr (.inl ⟨i2, rfl, hnw⟩)
      | cons i3 rest' => simp [stmtNonWalkOk] at hnw

/-- A statement no U instruction carries: `Sim`. -/
theorem stmt0_sound {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {host : Fe.Host.Host Env World}
    {I : ExecutionEnv} (hok : stmtOkB B P fns b r a st [] structs = some a')
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st) (hrel : StRel G s w hs) :
    Sim P host I base b r rest G s w fr a' 1 (.cont env hs) := by
  have hsp : statePathOk B (budgetOf B r.symbol) P fns b r a st [] = none := by simp [statePathOk]
  unfold stmtOkB at hok
  cases hnw : stmtNonWalkOk B P fns b r a st [] structs with
  | none => rw [hnw, hsp] at hok; cases hok
  | some a₁ =>
    rw [hnw] at hok; cases hok
    simp only [stmtNonWalkOk] at hnw
    split at hnw
    · next a₂ ht => cases hnw; exact tmpl0_sound ht hinv hat hrel
    · rw [opOk_nil] at hnw
      have hcn : callOkB B (budgetOf B r.symbol) P fns b r a st [] (!B.isEmpty) = none := rfl
      rw [hcn] at hnw
      dsimp only at hnw
      split at hnw
      · next a₂ hs0 => cases hnw; exact slot0_sound hs0 hinv hat hrel
      · exact obj0_sound hnw hinv hat hrel

/-- A non-walk statement one U instruction carries, other than a call: `Sim` of the instruction's run. -/
theorem stmt1_sound {B : Budgets} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {S : HSection} {i : HStmt} {o : BOut}
    (hok : stmtNonWalkOk B P fns b r a st [i] S.module.structs = some a')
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
        obtain ⟨g, ops, hinst⟩ := callOkB_inst hc
        exact absurd hinst (hrun.noCall g ops)
      · split at hok
        · next a₁ hs1 => cases hok; exact slot1_sound hs1 hinv hat hrel hrun
        · exact obj1_sound hok hinv hat hrel hrun

/-- A non-walk statement one U instruction carries, a call: C1's (`callOkB`). -/
theorem stmt1_call {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {i : HStmt} {g : String}
    {ops : List Fe.Sonatina.Operand} (hok : stmtNonWalkOk B P fns b r a st [i] structs = some a')
    (hsi : i.inst = .base (.call g ops)) : callOkB B (budgetOf B r.symbol) P fns b r a st [i] (!B.isEmpty) = some a' := by
  simp only [stmtNonWalkOk] at hok
  split at hok
  · next a₁ ht => exact absurd hsi (tmpl1_noCall ht g ops)
  · split at hok
    · next a₁ ho => exact absurd hsi (op1_noCall ho g ops)
    · split at hok
      · next a₁ hc => cases hok; exact hc
      · split at hok
        · next a₁ hs1 => exact absurd hsi (slot1_noCall hs1 g ops)
        · exact absurd hsi (obj1_noCall hok g ops)

/-- A non-walk statement two U instructions carry: `opOk`'s, `slotOk`'s, or `objOk`'s. -/
theorem stmt2_cases {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {i1 i2 : HStmt}
    (hok : stmtNonWalkOk B P fns b r a st [i1, i2] structs = some a') :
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
  have hcall : callOkB B (budgetOf B r.symbol) P fns b r a st [i1, i2] (!B.isEmpty) = none := by simp [callOkB]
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
    · next hns => exact .inr (.inr ⟨hno, hns, hok⟩)

theorem stmt2_i1_pure {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {i1 i2 : HStmt}
    (hok : stmtNonWalkOk B P fns b r a st [i1, i2] structs = some a') :
    (∃ z1 cop ox oy, i1 = ⟨[(z1, .int 1)], .base (.cmp cop ox oy)⟩) ∨
      (∃ u1 ty1 a1 a2, i1 = ⟨[(u1, ty1)], .base (.bin .add a1 a2)⟩) ∨
      (∃ p pty baseTy op k, i1 = ⟨[(p, pty)], .objProj baseTy op [.imm 256 k]⟩) := by
  rcases stmt2_cases hok with ho | ⟨-, hs⟩ | ⟨-, -, hobj⟩
  · exact .inl (op2_isCmp ho)
  · exact .inr (.inl (slot2_i1_add hs))
  · exact .inr (.inr (obj2_i1_proj hobj))

theorem stmt2_step1 {B : Budgets} {S : HSection} {I : ExecutionEnv} {i1 i2 : HStmt} {hs hs' : Fe.Sonatina.H.State}
    {env env' : HEnv} {vals : List Fe.Sonatina.H.Val}
    (hok : stmtNonWalkOk B P fns b r a st [i1, i2] S.module.structs = some a') (hinv : Inv G s base P b r fr env a)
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

theorem stmt2_noHalt {B : Budgets} {S : HSection} {I : ExecutionEnv} {i1 i2 : HStmt} {hs : Fe.Sonatina.H.State}
    {out : Fe.Sonatina.H.Outcome} (hok : stmtNonWalkOk B P fns b r a st [i1, i2] S.module.structs = some a')
    (hinv : Inv G s base P b r fr env a) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i1 (.halt out)) : False := by
  rcases stmt2_cases hok with ho | ⟨-, hslot⟩ | ⟨-, -, hobj⟩
  · exact op2_noHalt ho hinv hrun
  · exact slot2_noHalt hslot hinv hrun
  · exact obj2_noHalt hobj hinv hrel hrun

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
theorem segs0_run {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {base : Nat} {b : Body} {r : FnRec}
    {blk : Block} {env : HEnv} {rest : List Frame} {hs : Fe.Sonatina.H.State} {host : Fe.Host.Host Env World} :
    ∀ {segs : List (Statement × List HStmt)} {a a' : Abs} {G : W} {s : InterpState} {w : World} {fr : Frame},
    (∀ x ∈ segs, x.2 = []) → segsOkB B structs P fns b r a segs = some a' → Aligned blk fr segs →
    b.blocks[fr.block]? = some blk → Inv G s base P b r fr env a → StRel G s w hs →
    Sim P host I base b r rest G s w fr a' segs.length (.cont env hs)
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

/-- The statements before, at and after the first U instruction, aligned with the block. -/
theorem aligned_split {blk : Block} {fr : Frame} {pre post : List (Statement × List HStmt)} {st : Statement}
    {seg : List HStmt} (h : Aligned blk fr (pre ++ (st, seg) :: post)) :
    Aligned blk fr pre ∧ blk.statements[fr.stmt + pre.length]? = some st ∧
      ∀ fr' : Frame, fr'.stmt = fr.stmt + pre.length + 1 → Aligned blk fr' post := by
  refine ⟨fun j st' hj => h j st' ?_, h pre.length st (by simp), fun fr' hst j st' hj => ?_⟩
  · simp only [List.map_append, List.map_cons]
    rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
    exact hj
  · have hlen : (pre.map (·.1)).length = pre.length := by simp
    have := h (pre.length + 1 + j) st' (by
      simp only [List.map_append, List.map_cons]
      rw [List.getElem?_append_right (by omega), hlen,
        show pre.length + 1 + j - pre.length = j + 1 by omega, List.getElem?_cons_succ]
      exact hj)
    rw [hst, show fr.stmt + pre.length + 1 + j = fr.stmt + (pre.length + 1 + j) by omega]
    exact this

/-- Post-condition of running a segment list optionally headed by a `HeadDiv` instruction and optionally tailed by
    a `SplitStage` check (`SplitTarget`). -/
def BodyPost (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (base : Nat) (b : Body) (r : FnRec)
    (blk : Block) (tail : Option SplitStage) (rest : List Frame) (G : W) (s : InterpState) (w : World) (fr : Frame)
    (a : Abs) (n : Nat) : BOut → Prop
  | .cont env hs =>
    ∃ G' s' w' fr', G ≤ G' ∧ CellsKeep base s s' G G' ∧
      Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧ fr'.block = fr.block ∧ fr'.stmt = fr.stmt + n ∧
      Inv G' s' base P b r fr' env a ∧ StRel G' s' w' hs ∧
      (∀ stg, tail = some stg →
        AtStmt fr' blk stg.splitStmt ∧
        (∀ dest, stepTerm I env hs stg.bU.term = .goto dest → SplitTarget P host I base b r rest G' s' w' fr' env stg dest) ∧
        (∀ vals, stepTerm I env hs stg.bU.term ≠ .ret vals) ∧
        (∀ out, stepTerm I env hs stg.bU.term ≠ .halt out))
  | .halt out =>
    ∃ e, (∃ m s' w', Steps P host I ⟨fr :: rest⟩ s w m s' w' ∧ StepExits P host I m s' w' e) ∧ OutMatches out e

theorem BodyPost.toSim {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {blk : Block} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame} {a : Abs}
    {n : Nat} {o : BOut} (h : BodyPost P host I base b r blk none rest G s w fr a n o) :
    Sim P host I base b r rest G s w fr a n o := by
  cases o with
  | cont env hs =>
    obtain ⟨G', s', w', fr', hG, hk, hst, hb, hn, hinv, hrel, -⟩ := h
    exact ⟨G', s', w', fr', hG, hk, hst, hb, hn, hinv, hrel⟩
  | halt out => exact h

theorem BodyPost.ofSim {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {blk : Block} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame} {a : Abs}
    {n : Nat} {o : BOut} (h : Sim P host I base b r rest G s w fr a n o) :
    BodyPost P host I base b r blk none rest G s w fr a n o := by
  cases o with
  | cont env hs =>
    obtain ⟨G', s', w', fr', hG, hk, hst, hb, hn, hinv, hrel⟩ := h
    exact ⟨G', s', w', fr', hG, hk, hst, hb, hn, hinv, hrel, fun _ h => by cases h⟩
  | halt out => exact h

theorem BodyPost.halt {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {blk : Block} {tail : Option SplitStage} {rest : List Frame} {G : W} {s : InterpState} {w : World}
    {fr : Frame} {a₁ a₂ : Abs} {n₁ n₂ : Nat} {out : Fe.Sonatina.H.Outcome}
    (h : Sim P host I base b r rest G s w fr a₁ n₁ (.halt out)) :
    BodyPost P host I base b r blk tail rest G s w fr a₂ n₂ (.halt out) := h

theorem Sim.bind_post {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {blk : Block} {tail : Option SplitStage} {rest : List Frame} {G : W} {s : InterpState} {w : World}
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
    {r : FnRec} {blk : Block} {tail : Option SplitStage} {rest : List Frame} {G G₁ : W} {s s₁ : InterpState}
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

def tailInsts : BodyHead → Option SplitStage → List HStmt
  | .split2 _, _ => []
  | _, none => []
  | _, some stg => stg.tailInsts

@[simp]
def BodyHead.ofDiv : Option HeadDiv → BodyHead
  | none => .nil
  | some hd => .div hd

@[simp]
theorem tailInsts_ofDiv (hd : Option HeadDiv) (t : Option SplitStage) :
    tailInsts (BodyHead.ofDiv hd) t = match t with | none => [] | some stg => stg.tailInsts := by
  cases hd <;> cases t <;> rfl

@[simp]
theorem tailInsts_nil_eq (t : Option SplitStage) :
    tailInsts .nil t = match t with | none => [] | some stg => stg.tailInsts := by
  cases t <;> rfl

@[simp]
theorem tailInsts_div (hd : HeadDiv) (t : Option SplitStage) : tailInsts (.div hd) t = tailInsts .nil t := by
  cases t <;> rfl

@[simp]
theorem tailInsts_op2 (h2 : HeadOp2) (t : Option SplitStage) : tailInsts (.op2 h2) t = tailInsts .nil t := by
  cases t <;> rfl

@[simp]
theorem tailInsts_slot2 (s2 : HeadSlot2) (t : Option SplitStage) : tailInsts (.slot2 s2) t = tailInsts .nil t := by
  cases t <;> rfl

@[simp]
theorem tailInsts_obj2 (o2 : HeadObj2) (t : Option SplitStage) : tailInsts (.obj2 o2) t = tailInsts .nil t := by
  cases t <;> rfl

@[simp]
theorem tailInsts_stateWalk (sw : HeadStateWalk) (t : Option SplitStage) :
    tailInsts (.stateWalk sw) t = tailInsts .nil t := by
  cases t <;> rfl

def segsAtStmt0 (fr : Frame) : BodyHead → Nat
  | .nil => fr.stmt
  | .div _ => fr.stmt + 1
  | .op2 _ => fr.stmt + 1
  | .slot2 _ => fr.stmt + 1
  | .obj2 _ => fr.stmt + 1
  | .split2 _ => fr.stmt
  | .stateWalk _ => fr.stmt + 1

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

/-- What a run of a block's statements from a statement boundary gives the spec: the motive of `ExecBody`. -/
def BodyMotive (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (fns : List FnRec)
    (regionLen : Nat) (creations : List (String × ByteArray)) (I : ExecutionEnv) (env : HEnv) (stmts : List HStmt)
    (hs : Fe.Sonatina.H.State) (o : BOut) : Prop :=
  (stmts = [] → o = .cont env hs) ∧
  ∀ (b : Body) (r : FnRec) (blk : Block) (head : BodyHead) (segs : List (Statement × List HStmt))
    (tail : Option SplitStage) (a a' : Abs) (base : Nat) (G : W) (s : InterpState) (w : World)
    (fr : Frame) (rest : List Frame),
    stmts = bodyHeadInsts head (segs.flatMap (·.2) ++ tailInsts head tail) →
    segsOkB B structs P fns b r a segs = some a' →
    (∀ j st, (segs.map (·.1))[j]? = some st → blk.statements[segsAtStmt0 fr head + j]? = some st) →
    (∀ stg, tail = some stg → SplitStageOk P b r stg ∧ stg.preExit = a' ∧
      blk.statements[fr.stmt + segsStepCount segs head]? = some stg.splitStmt) →
    (∀ sp2, head = .split2 sp2 → segs = [] ∧ tail = some sp2.stg) →
    b.blocks[fr.block]? = some blk →
    segsBaseInv B structs P fns b r blk G s base fr env a head → StRel G s w hs →
    (budgetOf B r.symbol > 0 → G.req0 + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget) →
    (∀ out, o = .halt out → QuietB rest) →
    BodyPost P (specHost regionLen creations) I base b r blk tail rest G s w fr a' (segsStepCount segs head) o

theorem body_split_cont {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {b : Body} {r : FnRec}
    {blk : Block} {head : BodyHead} {segs : List (Statement × List HStmt)} {tail : Option SplitStage} {a a' : Abs}
    {base : Nat} {G : W} {s : InterpState} {w : World} {fr : Frame} {rest : List Frame} {env env' : HEnv}
    {hs hs' : Fe.Sonatina.H.State} {i : HStmt} {is : List HStmt} {o : BOut}
    (hst : i :: is = bodyHeadInsts head (segs.flatMap (·.2) ++ tailInsts head tail))
    (hok : segsOkB B structs P fns b r a segs = some a')
    (hal : ∀ j st, (segs.map (·.1))[j]? = some st → blk.statements[segsAtStmt0 fr head + j]? = some st)
    (htail : ∀ stg, tail = some stg → SplitStageOk P b r stg ∧ stg.preExit = a' ∧
      blk.statements[fr.stmt + segsStepCount segs head]? = some stg.splitStmt)
    (hsp2 : ∀ sp2, head = .split2 sp2 → segs = [] ∧ tail = some sp2.stg)
    (hb : b.blocks[fr.block]? = some blk)
    (hbi : segsBaseInv B structs P fns b r blk G s base fr env a head) (hrel : StRel G s w hs)
    (hbd : budgetOf B r.symbol > 0 → G.req0 + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget)
    (h_head : ∀ hd : HeadDiv, head = .div hd → i = hd.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr hd.postExit 1 (.cont env' hs'))
    (h_head2 : ∀ h2 : HeadOp2, head = .op2 h2 → i = h2.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr h2.postExit 1 (.cont env' hs'))
    (h_headS2 : ∀ s2 : HeadSlot2, head = .slot2 s2 → i = s2.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr s2.postExit 1 (.cont env' hs'))
    (h_headO2 : ∀ o2 : HeadObj2, head = .obj2 o2 → i = o2.inst →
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
    (h_segs : ∀ {a₁ a₂ : Abs} {st : Statement} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      stmtNonWalkOk B P fns b r a₁ st [i] structs = some a₂ → Inv G₁ s₁ base P b r fr₁ env a₁ → AtStmt fr₁ blk st →
      StRel G₁ s₁ w₁ hs → G₁.req0 = G.req0 →
      Sim P (specHost regionLen creations) I base b r rest G₁ s₁ w₁ fr₁ a₂ 1 (.cont env' hs'))
    (h_segs2 : ∀ {a₁ a₂ : Abs} {st : Statement} {i2 : HStmt} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      stmtNonWalkOk B P fns b r a₁ st [i, i2] structs = some a₂ → Inv G₁ s₁ base P b r fr₁ env a₁ → AtStmt fr₁ blk st →
      StRel G₁ s₁ w₁ hs →
      hs' = hs ∧
        ((∃ h2 : HeadOp2, h2.inst = i2 ∧ h2.st = st ∧ h2.preExit = a₁ ∧ h2.postExit = a₂ ∧
            h2.Valid P b r fr₁ env' ∧ Inv G₁ s₁ base P b r fr₁ env' h2.midAbs) ∨
          (∃ s2 : HeadSlot2, s2.inst = i2 ∧ s2.st = st ∧ s2.preExit = a₁ ∧ s2.postExit = a₂ ∧
            s2.Valid P b r fr₁ env' ∧ Inv G₁ s₁ base P b r fr₁ env' s2.midAbs) ∨
          (∃ o2 : HeadObj2, o2.inst = i2 ∧ o2.st = st ∧ o2.preExit = a₁ ∧ o2.postExit = a₂ ∧
            o2.Valid structs P b r G₁ s₁ fr₁ env' ∧ Inv G₁ s₁ base P b r fr₁ env' o2.midAbs)))
    (h_tail : ∀ stg : SplitStage, head = .nil → tail = some stg → stg.tailInst2? = none →
      segs.flatMap (·.2) = [] → i = stg.tailInst → is = [] →
      (∀ G₁ s₁ w₁ fr₁, Inv G₁ s₁ base P b r fr₁ env stg.preExit → AtStmt fr₁ blk stg.splitStmt →
        StRel G₁ s₁ w₁ hs → o = .cont env' hs' ∧ Inv G₁ s₁ base P b r fr₁ env' stg.preExit ∧
          StRel G₁ s₁ w₁ hs' ∧
          (∀ dest, stepTerm I env' hs' stg.bU.term = .goto dest →
            SplitTarget P (specHost regionLen creations) I base b r rest G₁ s₁ w₁ fr₁ env' stg dest) ∧
          (∀ vals, stepTerm I env' hs' stg.bU.term ≠ .ret vals) ∧
          (∀ out, stepTerm I env' hs' stg.bU.term ≠ .halt out)))
    (h_tail2 : ∀ stg : SplitStage, ∀ i2 : HStmt, head = .nil → tail = some stg →
      stg.tailInst2? = some i2 → segs.flatMap (·.2) = [] → i = stg.tailInst → is = [i2] →
      (∀ G₁ s₁ w₁ fr₁, Inv G₁ s₁ base P b r fr₁ env stg.preExit → AtStmt fr₁ blk stg.splitStmt →
        StRel G₁ s₁ w₁ hs → hs' = hs ∧
          ∃ sp2 : HeadSplit2, sp2.stg = stg ∧ sp2.inst = i2 ∧ sp2.Valid P b r fr₁ env' ∧
            Inv G₁ s₁ base P b r fr₁ env' stg.preExit))
    (ih : BodyMotive B structs P fns regionLen creations I env' is hs' o)
    (hq : ∀ out, o = .halt out → QuietB rest) :
    BodyPost P (specHost regionLen creations) I base b r blk tail rest G s w fr a' (segsStepCount segs head) o := by
  cases head with
  | div hd =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨hinv, rfl, hval, hat⟩ := hbi
    have hsim := h_head hd rfl rfl
    simp only [segsStepCount]
    refine Sim.bind_post hsim ?_
    intro G₂ s₂ w₂ fr₂ hG₂ _ _ hb₂ hn₂ hinv₂ hrel₂
    simpa [segsStepCount] using ih.2 b r blk .nil segs tail hd.postExit a' base G₂ s₂ w₂ fr₂ rest (by simp) hok
      (fun j st hj => by rw [segsAtStmt0, hn₂]; exact hal j st hj)
      (fun stg hts => by
        obtain ⟨h1, h2, h3⟩ := htail stg hts
        exact ⟨h1, h2, by simpa [segsStepCount, hn₂, Nat.add_assoc] using h3⟩)
      (fun _ h => by cases h) (by rw [hb₂]; exact hb) hinv₂ hrel₂ (fun hpos => hG₂.2.2.2.2.1 ▸ hbd hpos) hq
  | op2 h2 =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨hinv, rfl, hval, hat⟩ := hbi
    have hsim := h_head2 h2 rfl rfl
    simp only [segsStepCount]
    refine Sim.bind_post hsim ?_
    intro G₂ s₂ w₂ fr₂ hG₂ _ _ hb₂ hn₂ hinv₂ hrel₂
    simpa [segsStepCount] using ih.2 b r blk .nil segs tail h2.postExit a' base G₂ s₂ w₂ fr₂ rest (by simp) hok
      (fun j st hj => by rw [segsAtStmt0, hn₂]; exact hal j st hj)
      (fun stg hts => by
        obtain ⟨h1, h2', h3⟩ := htail stg hts
        exact ⟨h1, h2', by simpa [segsStepCount, hn₂, Nat.add_assoc] using h3⟩)
      (fun _ h => by cases h) (by rw [hb₂]; exact hb) hinv₂ hrel₂ (fun hpos => hG₂.2.2.2.2.1 ▸ hbd hpos) hq
  | slot2 s2 =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨hinv, rfl, hval, hat⟩ := hbi
    have hsim := h_headS2 s2 rfl rfl
    simp only [segsStepCount]
    refine Sim.bind_post hsim ?_
    intro G₂ s₂ w₂ fr₂ hG₂ _ _ hb₂ hn₂ hinv₂ hrel₂
    simpa [segsStepCount] using ih.2 b r blk .nil segs tail s2.postExit a' base G₂ s₂ w₂ fr₂ rest (by simp) hok
      (fun j st hj => by rw [segsAtStmt0, hn₂]; exact hal j st hj)
      (fun stg hts => by
        obtain ⟨h1, h2', h3⟩ := htail stg hts
        exact ⟨h1, h2', by simpa [segsStepCount, hn₂, Nat.add_assoc] using h3⟩)
      (fun _ h => by cases h) (by rw [hb₂]; exact hb) hinv₂ hrel₂ (fun hpos => hG₂.2.2.2.2.1 ▸ hbd hpos) hq
  | obj2 o2 =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨hinv, rfl, hval, hat⟩ := hbi
    have hsim := h_headO2 o2 rfl rfl
    simp only [segsStepCount]
    refine Sim.bind_post hsim ?_
    intro G₂ s₂ w₂ fr₂ hG₂ _ _ hb₂ hn₂ hinv₂ hrel₂
    simpa [segsStepCount] using ih.2 b r blk .nil segs tail o2.postExit a' base G₂ s₂ w₂ fr₂ rest (by simp) hok
      (fun j st hj => by rw [segsAtStmt0, hn₂]; exact hal j st hj)
      (fun stg hts => by
        obtain ⟨h1, h2', h3⟩ := htail stg hts
        exact ⟨h1, h2', by simpa [segsStepCount, hn₂, Nat.add_assoc] using h3⟩)
      (fun _ h => by cases h) (by rw [hb₂]; exact hb) hinv₂ hrel₂ (fun hpos => hG₂.2.2.2.2.1 ▸ hbd hpos) hq
  | split2 sp2 =>
    obtain ⟨rfl, rfl⟩ := hsp2 sp2 rfl
    simp only [bodyHeadInsts, tailInsts, List.flatMap_nil, List.nil_append, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨hval, hinv, hat⟩ := hbi
    obtain ⟨_, heq_a, -⟩ := htail sp2.stg rfl
    obtain ⟨ho, hrel', hinv', hgt, hret, hhalt⟩ := h_headSp2 sp2 rfl rfl rfl hval hinv hat hrel
    rw [ho]
    exact ⟨G, s, w, fr, W.le_refl G, CellsKeep.refl base s G, .refl _ _ _, rfl, by simp [segsStepCount],
      heq_a ▸ hinv', hrel', fun stg' hts => by cases hts; exact ⟨hat, hgt, hret, hhalt⟩⟩
  | stateWalk sw =>
    obtain ⟨hB, hmy, ha', hval⟩ := hbi
    cases hrem : sw.remInsts with
    | nil => exact absurd hrem hval.1
    | cons j rem' =>
      simp only [bodyHeadInsts, hrem, List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      have hres := h_walk hB hmy hrem hval hrel rfl
      cases hres with
      | contWalk hG₂ hk₂ hst₂ hb₂ hn₂ hB' hmy' hrest' ha'' hval' hrel' =>
        refine BodyPost.preSteps hG₂ hk₂ hst₂ hb₂ hn₂ ?_
        simpa [segsStepCount] using ih.2 b r blk (.stateWalk _) segs tail a a' base _ _ _ _ rest
          (by simp [bodyHeadInsts, hrest', tailInsts_stateWalk]) hok
          (fun k st hk => by rw [segsAtStmt0, hn₂]; exact hal k st hk)
          (fun stg hts => by
            obtain ⟨h1, h2, h3⟩ := htail stg hts
            exact ⟨h1, h2, by simpa [segsStepCount, hn₂] using h3⟩)
          (fun _ h => by cases h) (by rw [hb₂]; exact hb) ⟨hB', hmy', ha''.trans ha', hval'⟩ hrel'
          (fun hpos => hG₂.2.2.2.2.1 ▸ hbd hpos) hq
      | done hremNil hsim =>
        subst hremNil; subst ha'
        simp only [segsStepCount]
        refine Sim.bind_post hsim ?_
        intro G₂ s₂ w₂ fr₂ hG₂ _ _ hb₂ hn₂ hinv₂ hrel₂
        simpa [segsStepCount] using ih.2 b r blk .nil segs tail sw.a' a' base G₂ s₂ w₂ fr₂ rest
          (by simp [tailInsts_stateWalk]) hok
          (fun k st hk => by rw [segsAtStmt0, hn₂]; exact hal k st hk)
          (fun stg hts => by
            obtain ⟨h1, h2, h3⟩ := htail stg hts
            exact ⟨h1, h2, by simpa [segsStepCount, hn₂, Nat.add_assoc] using h3⟩)
          (fun _ h => by cases h) (by rw [hb₂]; exact hb) hinv₂ hrel₂
          (fun hpos => hG₂.2.2.2.2.1 ▸ hbd hpos) hq
  | nil =>
    dsimp only [bodyHeadInsts] at hst
    cases hfm : segs.flatMap (·.2) with
    | nil =>
      cases tail with
      | none => simp [tailInsts, hfm] at hst
      | some stg =>
        cases hi2 : stg.tailInst2? with
        | none =>
          simp only [tailInsts, SplitStage.tailInsts, hi2, Option.toList_none, hfm, List.nil_append,
            List.cons.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          obtain ⟨_, heq_a, hsp⟩ := htail stg rfl
          have h0 := segs_nil hfm.symm
          have hal' : Aligned blk fr segs := hal
          have hsim0 : Sim P (specHost regionLen creations) I base b r rest G s w fr a' segs.length (.cont env hs) :=
            segs0_run h0 hok hal' hb hbi hrel
          obtain ⟨G₁, s₁, w₁, fr₁, hG₁, hk₁, hst₁, hb₁, hn₁, hinv₁, hrel₁⟩ := hsim0
          have hat₁ : AtStmt fr₁ blk stg.splitStmt := hinv₁.atStmt (hb₁ ▸ hb) (by simpa [segsStepCount, hn₁] using hsp)
          obtain ⟨ho, hinv₁', hrel', hgt, hret, hhalt⟩ :=
            h_tail stg rfl rfl hi2 hfm rfl rfl G₁ s₁ w₁ fr₁ (heq_a ▸ hinv₁) hat₁ hrel₁
          rw [ho]
          refine ⟨G₁, s₁, w₁, fr₁, hG₁, hk₁, hst₁, hb₁, by simpa [segsStepCount] using hn₁, heq_a ▸ hinv₁', hrel', ?_⟩
          intro stg' hts
          cases hts
          exact ⟨hat₁, hgt, hret, hhalt⟩
        | some i2 =>
          simp only [tailInsts, SplitStage.tailInsts, hi2, Option.toList_some, hfm, List.nil_append,
            List.cons.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          obtain ⟨hok_s, heq_a, hsp⟩ := htail stg rfl
          have h0 := segs_nil hfm.symm
          have hal' : Aligned blk fr segs := hal
          have hsim0 : Sim P (specHost regionLen creations) I base b r rest G s w fr a' segs.length (.cont env hs) :=
            segs0_run h0 hok hal' hb hbi hrel
          obtain ⟨G₁, s₁, w₁, fr₁, hG₁, hk₁, hst₁, hb₁, hn₁, hinv₁, hrel₁⟩ := hsim0
          have hat₁ : AtStmt fr₁ blk stg.splitStmt := hinv₁.atStmt (hb₁ ▸ hb) (by simpa [segsStepCount, hn₁] using hsp)
          obtain ⟨rfl, sp2, hstg_eq, hi2_eq, hval2, hinv₁'⟩ :=
            h_tail2 stg i2 rfl rfl hi2 hfm rfl rfl G₁ s₁ w₁ fr₁ (heq_a ▸ hinv₁) hat₁ hrel₁
          have hpost2 := ih.2 b r blk (.split2 sp2) [] (some sp2.stg) stg.preExit stg.preExit base G₁ s₁ w₁ fr₁ rest
            (by simp [bodyHeadInsts, tailInsts, hi2_eq]) rfl
            (fun _ _ hj => by cases hj)
            (fun stg' hts => by
              cases hts
              exact ⟨hstg_eq ▸ hok_s, congrArg SplitStage.preExit hstg_eq, (by rw [hstg_eq]; simpa [segsStepCount, hn₁] using hsp)⟩)
            (fun sp2' hspEq => by cases hspEq; exact ⟨rfl, rfl⟩)
            (hb₁ ▸ hb) ⟨hval2, hstg_eq ▸ hinv₁', hstg_eq ▸ hat₁⟩ hrel₁
            (fun hpos => hG₁.2.2.2.2.1 ▸ hbd hpos) hq
          rw [hstg_eq] at hpost2
          rcases o with ⟨env'', hs''⟩ | out
          · obtain ⟨G₂, s₂, w₂, fr₂, hG₂, hk₂, hst₂, hb₂, hn₂, hinv₂, hrel₂, htail₂⟩ := hpost2
            exact ⟨G₂, s₂, w₂, fr₂, W.le_trans hG₁ hG₂, hk₁.trans hk₂ hG₁.2.2.2.1, hst₁.trans hst₂, hb₂.trans hb₁,
              by simp [segsStepCount, hn₁, hn₂], heq_a ▸ hinv₂, hrel₂, htail₂⟩
          · obtain ⟨e, ⟨m, s₂, w₂, hst₂, hx⟩, hm⟩ := hpost2
            exact ⟨e, ⟨m, s₂, w₂, hst₁.trans hst₂, hx⟩, hm⟩
    | cons i' is' =>
      rw [hfm, List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      obtain ⟨pre, st, tailSeg, post, rfl, hpre, his⟩ := segs_split hfm.symm
      obtain ⟨a₁, a₂, hp1, hp2, hp3⟩ := segsOk_append hok
      have hal' : Aligned blk fr (pre ++ (st, i :: tailSeg) :: post) := hal
      obtain ⟨halp, hstm, halq⟩ := aligned_split hal'
      have hlen : (pre ++ (st, i :: tailSeg) :: post).length = pre.length + (1 + post.length) := by
        simp only [List.length_append, List.length_cons]; omega
      simp only [segsStepCount]
      rw [hlen]
      refine Sim.bind_post (segs0_run hpre hp1 halp hb hbi hrel) ?_
      intro G₁ s₁ w₁ fr₁ hG₁ _ _ hb₁ hn₁ hinv₁ hrel₁
      have hat₁ : AtStmt fr₁ blk st := hinv₁.atStmt (hb₁ ▸ hb) (hn₁ ▸ hstm)
      rcases stmtOkB_nonempty hp2 with ⟨rfl, hnw1⟩ | ⟨i2, rfl, hnw2⟩ | hspw
      · refine Sim.bind_post (h_segs hnw1 hinv₁ hat₁ hrel₁ hG₁.2.2.2.2.1) ?_
        intro G₂ s₂ w₂ fr₂ hG₂ _ _ hb₂ hn₂ hinv₂ hrel₂
        simpa [segsStepCount] using ih.2 b r blk .nil post tail a₂ a' base G₂ s₂ w₂ fr₂ rest (by simp [his]) hp3
          (fun j st' hj => halq fr₂ (by rw [hn₂, hn₁]) j st' hj)
          (fun stg hts => by
            obtain ⟨h1, h2, h3⟩ := htail stg hts
            refine ⟨h1, h2, ?_⟩
            simp only [segsStepCount, hn₂, hn₁, List.length_append, List.length_cons] at h3 ⊢
            rw [show fr.stmt + pre.length + 1 + post.length = fr.stmt + (pre.length + (post.length + 1)) by omega]
            exact h3)
          (fun _ h => by cases h) (by rw [hb₂, hb₁]; exact hb) hinv₂ hrel₂
          (fun hpos => (hG₂.2.2.2.2.1.trans hG₁.2.2.2.2.1) ▸ hbd hpos) hq
      · rcases h_segs2 hnw2 hinv₁ hat₁ hrel₁ with
          ⟨rfl, ⟨h2, rfl, rfl, rfl, rfl, hval2, hinv2⟩ | ⟨s2, rfl, rfl, rfl, rfl, hval2, hinv2⟩ |
            ⟨o2, rfl, rfl, rfl, rfl, hval2, hinv2⟩⟩
        · simpa [segsStepCount] using ih.2 b r blk (.op2 h2) post tail h2.postExit a' base G₁ s₁ w₁ fr₁ rest
            (by simp [his]) hp3
            (fun j st' hj => by simpa [segsAtStmt0, Frame.succ] using halq fr₁.succ (by simp [Frame.succ, hn₁]) j st' hj)
            (fun stg hts => by
              obtain ⟨h1, h2', h3⟩ := htail stg hts
              refine ⟨h1, h2', ?_⟩
              simp only [segsStepCount, hn₁, List.length_append, List.length_cons] at h3 ⊢
              rw [show fr.stmt + pre.length + (1 + post.length) = fr.stmt + (pre.length + (post.length + 1)) by omega]
              exact h3)
            (fun _ h => by cases h) (by rw [hb₁]; exact hb) ⟨hinv2, rfl, hval2, hat₁⟩ hrel₁
            (fun hpos => hG₁.2.2.2.2.1 ▸ hbd hpos) hq
        · simpa [segsStepCount] using ih.2 b r blk (.slot2 s2) post tail s2.postExit a' base G₁ s₁ w₁ fr₁ rest
            (by simp [his]) hp3
            (fun j st' hj => by simpa [segsAtStmt0, Frame.succ] using halq fr₁.succ (by simp [Frame.succ, hn₁]) j st' hj)
            (fun stg hts => by
              obtain ⟨h1, h2', h3⟩ := htail stg hts
              refine ⟨h1, h2', ?_⟩
              simp only [segsStepCount, hn₁, List.length_append, List.length_cons] at h3 ⊢
              rw [show fr.stmt + pre.length + (1 + post.length) = fr.stmt + (pre.length + (post.length + 1)) by omega]
              exact h3)
            (fun _ h => by cases h) (by rw [hb₁]; exact hb) ⟨hinv2, rfl, hval2, hat₁⟩ hrel₁
            (fun hpos => hG₁.2.2.2.2.1 ▸ hbd hpos) hq
        · simpa [segsStepCount] using ih.2 b r blk (.obj2 o2) post tail o2.postExit a' base G₁ s₁ w₁ fr₁ rest
            (by simp [his]) hp3
            (fun j st' hj => by simpa [segsAtStmt0, Frame.succ] using halq fr₁.succ (by simp [Frame.succ, hn₁]) j st' hj)
            (fun stg hts => by
              obtain ⟨h1, h2', h3⟩ := htail stg hts
              refine ⟨h1, h2', ?_⟩
              simp only [segsStepCount, hn₁, List.length_append, List.length_cons] at h3 ⊢
              rw [show fr.stmt + pre.length + (1 + post.length) = fr.stmt + (pre.length + (post.length + 1)) by omega]
              exact h3)
            (fun _ h => by cases h) (by rw [hb₁]; exact hb) ⟨hinv2, rfl, hval2, hat₁⟩ hrel₁
            (fun hpos => hG₁.2.2.2.2.1 ▸ hbd hpos) hq
      · obtain ⟨frW, sw, hstW, hbW, hnW, hBW, hmyW, hremW, ha'W, hvalW⟩ :=
          statePath_start (regionLen := regionLen) (creations := creations) (I := I) (w := w₁) (rest := rest)
            hspw hinv₁ hat₁
        refine BodyPost.preSteps (W.le_refl G₁) (CellsKeep.refl base s₁ G₁) hstW hbW hnW ?_
        have hres := h_walk hBW hmyW hremW hvalW hrel₁ hG₁.2.2.2.2.1
        cases hres with
        | contWalk hG₂ hk₂ hst₂ hb₂ hn₂ hB' hmy' hrest' ha'' hval' hrel' =>
          refine BodyPost.preSteps hG₂ hk₂ hst₂ hb₂ hn₂ ?_
          simpa [segsStepCount] using ih.2 b r blk (.stateWalk _) post tail a₂ a' base _ _ _ _ rest
            (by simp [bodyHeadInsts, hrest', his, tailInsts_stateWalk, List.append_assoc]) hp3
            (fun j st' hj => by simpa [segsAtStmt0, hn₂, hnW, Frame.succ] using halq fr₁.succ (by simp [Frame.succ, hn₁]) j st' hj)
            (fun stg hts => by
              obtain ⟨h1, h2', h3⟩ := htail stg hts
              refine ⟨h1, h2', ?_⟩
              simp only [segsStepCount, hn₂, hnW, hn₁, List.length_append, List.length_cons] at h3 ⊢
              rw [show fr.stmt + pre.length + (1 + post.length) = fr.stmt + (pre.length + (post.length + 1)) by omega]
              exact h3)
            (fun _ h => by cases h) (by rw [hb₂, hbW, hb₁]; exact hb)
            ⟨hB', hmy', ha''.trans ha'W, hval'⟩ hrel'
            (fun hpos => (hG₂.2.2.2.2.1.trans hG₁.2.2.2.2.1) ▸ hbd hpos) hq
        | done hremNil hsim =>
          rw [ha'W] at hsim
          refine Sim.bind_post hsim ?_
          intro G₂ s₂ w₂ fr₂ hG₂ _ _ hb₂ hn₂ hinv₂ hrel₂
          simpa [segsStepCount] using ih.2 b r blk .nil post tail a₂ a' base G₂ s₂ w₂ fr₂ rest
            (by simp [his, hremNil]) hp3
            (fun j st' hj => halq fr₂ (by rw [hn₂, hnW, hn₁]) j st' hj)
            (fun stg hts => by
              obtain ⟨h1, h2, h3⟩ := htail stg hts
              refine ⟨h1, h2, ?_⟩
              simp only [segsStepCount, hn₂, hnW, hn₁, List.length_append, List.length_cons] at h3 ⊢
              rw [show fr.stmt + pre.length + 1 + post.length = fr.stmt + (pre.length + (post.length + 1)) by omega]
              exact h3)
            (fun _ h => by cases h) (by rw [hb₂, hbW, hb₁]; exact hb) hinv₂ hrel₂
            (fun hpos => (hG₂.2.2.2.2.1.trans hG₁.2.2.2.2.1) ▸ hbd hpos) hq

theorem body_split_halt {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {b : Body} {r : FnRec}
    {blk : Block} {head : BodyHead} {segs : List (Statement × List HStmt)} {tail : Option SplitStage} {a a' : Abs}
    {base : Nat} {G : W} {s : InterpState} {w : World} {fr : Frame} {rest : List Frame} {out : Fe.Sonatina.H.Outcome}
    {i : HStmt} {is : List HStmt}
    (hst : i :: is = bodyHeadInsts head (segs.flatMap (·.2) ++ tailInsts head tail))
    (hok : segsOkB B structs P fns b r a segs = some a')
    (hal : ∀ j st, (segs.map (·.1))[j]? = some st → blk.statements[segsAtStmt0 fr head + j]? = some st)
    (htail : ∀ stg, tail = some stg → SplitStageOk P b r stg ∧ stg.preExit = a' ∧
      blk.statements[fr.stmt + segsStepCount segs head]? = some stg.splitStmt)
    (hsp2 : ∀ sp2, head = .split2 sp2 → segs = [] ∧ tail = some sp2.stg)
    (hb : b.blocks[fr.block]? = some blk)
    (hbi : segsBaseInv B structs P fns b r blk G s base fr env a head) (hrel : StRel G s w hs)
    (h_head : ∀ hd : HeadDiv, head = .div hd → i = hd.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr hd.postExit 1 (.halt out))
    (h_head2 : ∀ h2 : HeadOp2, head = .op2 h2 → i = h2.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr h2.postExit 1 (.halt out))
    (h_headS2 : ∀ s2 : HeadSlot2, head = .slot2 s2 → i = s2.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr s2.postExit 1 (.halt out))
    (h_headO2 : ∀ o2 : HeadObj2, head = .obj2 o2 → i = o2.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr o2.postExit 1 (.halt out))
    (h_headSp2 : ∀ sp2 : HeadSplit2, head = .split2 sp2 → i = sp2.inst →
      sp2.Valid P b r fr env → Inv G s base P b r fr env sp2.stg.preExit → AtStmt fr blk sp2.stg.splitStmt →
      StRel G s w hs → False)
    (h_walk : ∀ {sw : HeadStateWalk} {rem' : List HStmt} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      sw.B = B → sw.myBudget = budgetOf B r.symbol → sw.remInsts = i :: rem' →
      sw.Valid P fns b r blk G₁ s₁ base fr₁ env → StRel G₁ s₁ w₁ hs → G₁.req0 = G.req0 →
      ∃ e, (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr₁ :: rest⟩ s₁ w₁ m s' w' ∧
        StepExits P (specHost regionLen creations) I m s' w' e) ∧ OutMatches out e)
    (h_segs : ∀ {a₁ a₂ : Abs} {st : Statement} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      stmtNonWalkOk B P fns b r a₁ st [i] structs = some a₂ → Inv G₁ s₁ base P b r fr₁ env a₁ → AtStmt fr₁ blk st →
      StRel G₁ s₁ w₁ hs → G₁.req0 = G.req0 →
      Sim P (specHost regionLen creations) I base b r rest G₁ s₁ w₁ fr₁ a₂ 1 (.halt out))
    (h_segs2 : ∀ {a₁ a₂ : Abs} {st : Statement} {i2 : HStmt} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      stmtNonWalkOk B P fns b r a₁ st [i, i2] structs = some a₂ → Inv G₁ s₁ base P b r fr₁ env a₁ →
      StRel G₁ s₁ w₁ hs → False)
    (h_tail : ∀ stg : SplitStage, head = .nil → tail = some stg → stg.tailInst2? = none → i = stg.tailInst →
      ∀ G₁ s₁ w₁ fr₁, Inv G₁ s₁ base P b r fr₁ env stg.preExit → AtStmt fr₁ blk stg.splitStmt →
        StRel G₁ s₁ w₁ hs → False)
    (h_tail2 : ∀ stg : SplitStage, ∀ i2 : HStmt, head = .nil → tail = some stg →
      stg.tailInst2? = some i2 → i = stg.tailInst →
      ∀ G₁ s₁ w₁ fr₁, Inv G₁ s₁ base P b r fr₁ env stg.preExit → AtStmt fr₁ blk stg.splitStmt →
        StRel G₁ s₁ w₁ hs → False) :
    BodyPost P (specHost regionLen creations) I base b r blk tail rest G s w fr a' (segsStepCount segs head) (.halt out) := by
  cases head with
  | div hd =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact BodyPost.halt (h_head hd rfl rfl)
  | op2 h2 =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact BodyPost.halt (h_head2 h2 rfl rfl)
  | slot2 s2 =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact BodyPost.halt (h_headS2 s2 rfl rfl)
  | obj2 o2 =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact BodyPost.halt (h_headO2 o2 rfl rfl)
  | split2 sp2 =>
    obtain ⟨rfl, rfl⟩ := hsp2 sp2 rfl
    simp only [bodyHeadInsts, tailInsts, List.flatMap_nil, List.nil_append, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact False.elim (h_headSp2 sp2 rfl rfl hbi.1 hbi.2.1 hbi.2.2 hrel)
  | stateWalk sw =>
    obtain ⟨hB, hmy, _, hval⟩ := hbi
    cases hrem : sw.remInsts with
    | nil => exact absurd hrem hval.1
    | cons j rem' =>
      simp only [bodyHeadInsts, hrem, List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      exact h_walk hB hmy hrem hval hrel rfl
  | nil =>
    dsimp only [bodyHeadInsts] at hst
    cases hfm : segs.flatMap (·.2) with
    | nil =>
      cases tail with
      | none => simp [tailInsts, hfm] at hst
      | some stg =>
        cases hi2 : stg.tailInst2? with
        | none =>
          simp only [tailInsts, SplitStage.tailInsts, hi2, Option.toList_none, hfm, List.nil_append,
            List.cons.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          obtain ⟨_, heq_a, hsp⟩ := htail stg rfl
          have h0 := segs_nil hfm.symm
          obtain ⟨G₁, s₁, w₁, fr₁, _, _, _, hb₁, hn₁, hinv₁, hrel₁⟩ :=
            segs0_run (host := specHost regionLen creations) (I := I) (rest := rest) h0 hok hal hb hbi hrel
          have hat₁ : AtStmt fr₁ blk stg.splitStmt := hinv₁.atStmt (hb₁ ▸ hb) (by simpa [segsStepCount, hn₁] using hsp)
          exact False.elim (h_tail stg rfl rfl hi2 rfl G₁ s₁ w₁ fr₁ (heq_a ▸ hinv₁) hat₁ hrel₁)
        | some i2 =>
          simp only [tailInsts, SplitStage.tailInsts, hi2, Option.toList_some, hfm, List.nil_append,
            List.cons.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          obtain ⟨_, heq_a, hsp⟩ := htail stg rfl
          have h0 := segs_nil hfm.symm
          obtain ⟨G₁, s₁, w₁, fr₁, _, _, _, hb₁, hn₁, hinv₁, hrel₁⟩ :=
            segs0_run (host := specHost regionLen creations) (I := I) (rest := rest) h0 hok hal hb hbi hrel
          have hat₁ : AtStmt fr₁ blk stg.splitStmt := hinv₁.atStmt (hb₁ ▸ hb) (by simpa [segsStepCount, hn₁] using hsp)
          exact False.elim (h_tail2 stg i2 rfl rfl hi2 rfl G₁ s₁ w₁ fr₁ (heq_a ▸ hinv₁) hat₁ hrel₁)
    | cons i' is' =>
      rw [hfm, List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      obtain ⟨pre, st, tailSeg, post, rfl, hpre, his⟩ := segs_split hfm.symm
      obtain ⟨a₁, a₂, hp1, hp2, hp3⟩ := segsOk_append hok
      have hal' : Aligned blk fr (pre ++ (st, i :: tailSeg) :: post) := hal
      obtain ⟨halp, hstm, _⟩ := aligned_split hal'
      have hlen : (pre ++ (st, i :: tailSeg) :: post).length = pre.length + (1 + post.length) := by
        simp only [List.length_append, List.length_cons]; omega
      simp only [segsStepCount]
      rw [hlen]
      refine Sim.bind_post (segs0_run hpre hp1 halp hb hbi hrel) ?_
      intro G₁ s₁ w₁ fr₁ hG₁ _ _ hb₁ hn₁ hinv₁ hrel₁
      have hat₁ : AtStmt fr₁ blk st := hinv₁.atStmt (hb₁ ▸ hb) (hn₁ ▸ hstm)
      rcases stmtOkB_nonempty hp2 with ⟨rfl, hnw1⟩ | ⟨i2, rfl, hnw2⟩ | hspw
      · exact BodyPost.halt (h_segs hnw1 hinv₁ hat₁ hrel₁ hG₁.2.2.2.2.1)
      · exact False.elim (h_segs2 hnw2 hinv₁ hrel₁)
      · obtain ⟨frW, sw, hstW, hbW, hnW, hBW, hmyW, hremW, _, hvalW⟩ :=
          statePath_start (regionLen := regionLen) (creations := creations) (I := I) (w := w₁) (rest := rest)
            hspw hinv₁ hat₁
        refine BodyPost.preSteps (W.le_refl G₁) (CellsKeep.refl base s₁ G₁) hstW hbW hnW ?_
        exact h_walk hBW hmyW hremW hvalW hrel₁ hG₁.2.2.2.2.1

/-- Linkage helpers for chains in `BlocksMotive`. -/
theorem stageStmtCount_eq_length : ∀ stgs : List SplitStage,
    (stgs.flatMap fun s => s.preSegs.map (·.1) ++ [s.splitStmt]).length =
      (stgs.map fun s => s.preSegs.length + 1).sum
  | [] => by simp
  | s :: stgs => by
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, List.length_nil,
      Nat.zero_add, List.map_cons, List.sum_cons, stageStmtCount_eq_length stgs]

def stageStmtCount (stgs : List SplitStage) : Nat := (stgs.map fun s => s.preSegs.length + 1).sum

theorem stageStmtCount_snoc (pre : List SplitStage) (stg : SplitStage) :
    stageStmtCount (pre ++ [stg]) = stageStmtCount pre + (stg.preSegs.length + 1) := by
  simp [stageStmtCount, List.sum_append]

theorem ChainLinked.sts_eq {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {exitU : Nat} {exitBU : HBlock} {tailOffset : Nat} {tailBase : Abs}
    {tailSegs : List (Statement × List HStmt)} {exit : Abs} :
    ∀ {suf : List SplitStage} {u : Nat} {bU : HBlock} {pos : Nat} {a : Abs} {sts : List Statement},
    ChainLinked B structs P f fns body r exitU exitBU tailOffset tailBase tailSegs exit suf u bU pos a sts →
    sts = (suf.flatMap fun s => s.preSegs.map (·.1) ++ [s.splitStmt]) ++ tailSegs.map (·.1)
  | [], _, _, _, _, _, h => (segsOf_spec h.2.2.2.2.2.1).1.symm
  | stg :: suf, _, _, _, _, _, h => by
    obtain ⟨_, _, _, _, _, _, _, _, remSts, _, hsts, _, _, _, _, hlink⟩ := h
    simp [hsts, ChainLinked.sts_eq hlink]

theorem ChainLinked.block? {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {exitU : Nat} {exitBU : HBlock} {tailOffset : Nat} {tailBase : Abs}
    {tailSegs : List (Statement × List HStmt)} {exit : Abs} :
    ∀ {suf : List SplitStage} {u : Nat} {bU : HBlock} {pos : Nat} {a : Abs} {sts : List Statement},
    ChainLinked B structs P f fns body r exitU exitBU tailOffset tailBase tailSegs exit suf u bU pos a sts →
    f.block? u = some bU
  | [], _, _, _, _, _, h => h.1 ▸ h.2.1 ▸ h.2.2.2.2.1
  | _ :: _, _, _, _, _, _, h => h.1 ▸ h.2.1 ▸ h.2.2.2.2.1

theorem ChainFacts.linked_of_none {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {cs : ChainSh}
    (F : ChainFacts B structs P f fns body r cs) (hnoA : cs.assertMsgAlloc? = none) :
    ChainLinked B structs P f fns body r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs cs.exit
      cs.stages cs.u cs.entryBU 0 cs.base (carried cs.blkN cs.exitBU.term) := by
  rcases F.assertOrLinked with ⟨_, _, hA, -⟩ | ⟨-, hl⟩
  · rw [hnoA] at hA; cases hA
  · exact hl

theorem ChainFacts.noAssert_of_mem {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {cs : ChainSh} {stg : SplitStage}
    (F : ChainFacts B structs P f fns body r cs) (h : stg ∈ cs.stages) :
    cs.assertMsgAlloc? = none := by
  rcases F.assertOrLinked with ⟨_, _, _, hnil, -⟩ | ⟨hnoA, -⟩
  · rw [hnil] at h; cases h
  · exact hnoA

theorem ChainFacts.stmtList_eq {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {cs : ChainSh}
    (F : ChainFacts B structs P f fns body r cs) (hnoA : cs.assertMsgAlloc? = none) :
    cs.stmtList = carried cs.blkN cs.exitBU.term :=
  (ChainLinked.sts_eq (F.linked_of_none hnoA)).symm

theorem ChainFacts.sts_drop {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {cs : ChainSh} (F : ChainFacts B structs P f fns body r cs)
    (hnoA : cs.assertMsgAlloc? = none)
    {pre suf : List SplitStage} {u : Nat} {bU : HBlock} {pos : Nat} {a : Abs} {sts : List Statement}
    (hpp : pre ++ suf = cs.stages)
    (hl : ChainLinked B structs P f fns body r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs cs.exit suf u bU
      pos a sts) :
    ∀ j st, sts[j]? = some st → cs.blkN.statements[stageStmtCount pre + j]? = some st := by
  intro j st hj
  have hc : carried cs.blkN cs.exitBU.term =
      (pre.flatMap fun s => s.preSegs.map (·.1) ++ [s.splitStmt]) ++ sts := by
    rw [← F.stmtList_eq hnoA]
    unfold ChainSh.stmtList
    rw [← hpp, List.flatMap_append, List.append_assoc, ChainLinked.sts_eq hl]
  have hlen : (pre.flatMap fun s => s.preSegs.map (·.1) ++ [s.splitStmt]).length = stageStmtCount pre :=
    stageStmtCount_eq_length pre
  apply carried_get (t := cs.exitBU.term)
  rw [hc, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  exact hj

/-- Chain continuation state inside `BlocksMotive` for suffix `suf` of `cs.stages`. -/
def ChainCont (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec)
    (b : Body) (r : FnRec) (G : W) (s : InterpState) (base : Nat) (fr : Frame) (env : HEnv) (id : Nat) (cs : ChainSh) :
    Prop :=
  cs.assertMsgAlloc? = none ∧
  ∃ pre, ∃ suf, ∃ hd : Option HeadDiv, ∃ u bU pos a sts,
    pre ++ suf = cs.stages ∧
    ChainLinked B structs P f fns b r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs cs.exit
      suf u bU pos a sts ∧
    id = u ∧ fr.block = cs.n ∧ bU.phis = [] ∧
    fr.stmt + (if hd.isSome then 1 else 0) = stageStmtCount pre ∧
    match hd with
    | none => pos = 0 ∧ Inv G s base P b r fr env a
    | some d => pos = 1 ∧ d.u = u ∧ d.postExit = a ∧ Inv G s base P b r fr env d.preExit ∧
      d.Valid P b r fr env ∧ AtStmt fr cs.blkN d.st ∧ bU.body[0]? = some d.inst

/-- Middle-block state for `divChecked` inside `BlocksMotive`. -/
def DivMidAt (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec)
    (b : Body) (r : FnRec) (G : W) (s : InterpState) (base : Nat) (fr : Frame) (env : HEnv) (id : Nat) (cs : ChainSh) :
    Prop :=
  ∃ pre, ∃ stg, ∃ suf, ∃ dm : DivMid, ∃ remSts bUNext,
    pre ++ stg :: suf = cs.stages ∧
    ChainLinked B structs P f fns b r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs cs.exit
      (stg :: suf) stg.u stg.bU stg.startPos stg.base (stg.preSegs.map (·.1) ++ stg.splitStmt :: remSts) ∧
    id = dm.midU ∧ f.block? dm.midU = some dm.bMid ∧
    dm.nextU = stg.nextU ∧ dm.st = stg.splitStmt ∧ dm.preExit = stg.preExit ∧ dm.postExit = stg.postExit ∧
    stg.nextPos = 0 ∧ bUNext.phis = [] ∧ f.block? stg.nextU = some bUNext ∧
    fr.block = cs.n ∧ fr.stmt = stageStmtCount pre + stg.preSegs.length ∧
    AtStmt fr cs.blkN dm.st ∧ Inv G s base P b r fr env dm.preExit ∧ dm.Valid P b r fr env

/-- What a run of an accepted function from its prologue, chain entry/continuation, `divChecked` middle block, or
    helper block gives the spec: the motive of `ExecBlocks`. -/
def BlocksMotive (B : Budgets) (P : Program) (S : HSection) (fns : List FnRec) (regionLen : Nat)
    (creations : List (String × ByteArray)) (I : ExecutionEnv) (f : HFunc) (env : HEnv) (prev : Option Nat) (id : Nat)
    (hs : Fe.Sonatina.H.State) (o : FOut) : Prop :=
  ∀ (r : FnRec) (sh : Shape) (base : Nat) (G : W) (s : InterpState) (w : World) (fr : Frame) (rest : List Frame),
    shapeOfB B P S.module fns r = some sh → f = sh.f →
    (budgetOf B r.symbol > 0 → G.req0 + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget) →
    ((id = sh.pro.id ∧ fr.block = sh.body.entry ∧ fr.stmt = 0 ∧
        Inv G s base P sh.body r fr env (entryAbsB (!B.isEmpty) P sh.body r sh.f.params)) ∨
      (∃ cs ∈ sh.chains, id = cs.u ∧ fr.block = cs.n ∧ fr.stmt = 0 ∧
        ∀ env₁, Fe.Sonatina.H.enter S.module.structs env prev cs.entryBU = some env₁ →
          Inv G s base P sh.body r fr env₁ (headAbsChain cs)) ∨
      (∃ cs ∈ sh.chains, ChainCont B S.module.structs P sh.f fns sh.body r G s base fr env id cs) ∨
      (∃ cs ∈ sh.chains, DivMidAt B S.module.structs P sh.f fns sh.body r G s base fr env id cs) ∨
      (∃ hk, r.helpers.lookup id = some hk ∧ HelperExit P (specHost regionLen creations) I ⟨fr :: rest⟩ s w hk)) →
    StRel G s w hs →
    (∀ vals hs', o = .ret vals hs' → ∃ v G' s' w' fr', G ≤ G' ∧ G'.spent ≤ budgetOf B r.symbol ∧
        CellsKeep base s s' G G' ∧
        Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧ AtReturn fr' v ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → QuietB rest → ∃ e, (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
        m s' w' ∧ StepExits P (specHost regionLen creations) I m s' w' e) ∧ OutMatches out e)

private theorem divMid_phis {P : Program} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {dm : DivMid}
    (h : dm.Valid P b r fr env) : dm.bMid.phis = [] := by
  rcases h.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmPhis, -⟩
  exact hmPhis

private theorem divMid_panic {P : Program} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {dm : DivMid}
    (h : dm.Valid P b r fr env) : r.helpers.lookup dm.panicOvfU = some (.panic 0x11) := by
  rcases h.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpan, -⟩
  exact hpan

private theorem stageStmtCount_eq_stmtList_len (stages : List SplitStage)
    (tailSegs : List (Statement × List HStmt)) :
    stageStmtCount stages + tailSegs.length =
      (stages.flatMap (fun s => s.preSegs.map (·.1) ++ [s.splitStmt]) ++ tailSegs.map (·.1)).length := by
  induction stages with
  | nil => simp [stageStmtCount]
  | cons s rest ih =>
    simp only [stageStmtCount, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_append, List.length_map, List.length_cons, List.length_nil]
    simp only [stageStmtCount, List.length_append, List.length_map] at ih
    omega

private theorem chain_nil_body_eq {hd : Option HeadDiv} {bU : HBlock} {pos : Nat}
    {segs : List (Statement × List HStmt)} (hflat : bU.body.drop pos = segs.flatMap (·.2))
    (h0 : hd = none → pos = 0)
    (h1 : ∀ d, hd = some d → pos = 1 ∧ bU.body[0]? = some d.inst) :
    bU.body = bodyHeadInsts (BodyHead.ofDiv hd) (segs.flatMap (·.2)) := by
  cases hd with
  | none => rw [h0 rfl, List.drop_zero] at hflat; exact hflat
  | some d =>
    obtain ⟨hp, hi0⟩ := h1 d rfl
    cases hb : bU.body with
    | nil => rw [hb] at hi0; cases hi0
    | cons i0 is0 =>
      rw [hb] at hi0; simp only [List.getElem?_cons_zero, Option.some.injEq] at hi0
      rw [hb, hp, List.drop_succ_cons, List.drop_zero] at hflat
      rw [hi0, hflat]; rfl

private theorem chain_cons_body_eq {hd : Option HeadDiv} {stg : SplitStage}
    (hdrop : stg.bU.body.drop stg.startPos = stg.preSegs.flatMap (·.2) ++ stg.tailInsts)
    (h0 : hd = none → stg.startPos = 0)
    (h1 : ∀ d, hd = some d → stg.startPos = 1 ∧ stg.bU.body[0]? = some d.inst) :
    stg.bU.body = bodyHeadInsts (BodyHead.ofDiv hd) (stg.preSegs.flatMap (·.2) ++ stg.tailInsts) := by
  cases hd with
  | none => rw [h0 rfl, List.drop_zero] at hdrop; exact hdrop
  | some d =>
    obtain ⟨hp, hi0⟩ := h1 d rfl
    cases hb : stg.bU.body with
    | nil => rw [hb] at hi0; cases hi0
    | cons i0 is0 =>
      rw [hb] at hi0; simp only [List.getElem?_cons_zero, Option.some.injEq] at hi0
      rw [hb, hp, List.drop_succ_cons, List.drop_zero] at hdrop
      rw [hi0, hdrop]; rfl

theorem enter_noPhis {structs : List (String × List Fe.Sonatina.Ty)} {env : HEnv} {prev : Option Nat} {b : HBlock}
    (hp : b.phis = []) : Fe.Sonatina.H.enter structs env prev b = some env := by
  simp [Fe.Sonatina.H.enter, hp, bindVals]

theorem block?_head {f : HFunc} {e : HBlock} (h : f.blocks.head? = some e) : f.block? e.id = some e := by
  obtain ⟨name, params, rets, blocks⟩ := f
  cases blocks with
  | nil => cases h
  | cons e' bs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp [HFunc.block?]

/-! ## The function -/

/-- **A function read statement by statement**: `enter` makes the frame, the run of the blocks from the prologue
    (`BlocksMotive`) does the rest, and the caller's ghost world takes in what the callee's holds (`W.afterCall`). -/
theorem shapeFunc_sound {B : Budgets} {P : Program} {S : HSection} {fns : List FnRec} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {r : FnRec} {sh : Shape} {fid : FuncId} {f : HFunc}
    {e : HBlock} {env : HEnv} {vs : List Fe.Sonatina.H.Val} {hs : Fe.Sonatina.H.State} {o : FOut} {G : W}
    {s : InterpState} {w : World} {args : Array Value} {effects : Array (Nat × Ref)} {rest : List Frame}
    (hsh : shapeOfB B P S.module fns r = some sh) (hfid : r.func? = some fid)
    (hf : S.module.func? r.symbol = some f) (he : f.blocks.head? = some e)
    (hp : bindVals S.module.structs {} f.params vs = some env)
    (ihr : BlocksMotive B P S fns regionLen creations I f env none e.id hs o)
    (hbd : budgetOf B r.symbol > 0 → G.req0 + G.spent + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget)
    (ha : ArgsRelB G s r args effects vs) (hec : !B.isEmpty = true → ErasedCapsRel P r args) (hrel : StRel G s w hs) :
    FuncPost B P regionLen creations I r fid args effects rest G s w o := by
  have F := shapeFacts hsh
  obtain rfl : fid = sh.fid := by rw [F.fid] at hfid; exact (Option.some.inj hfid).symm
  rw [F.func] at hf; cases hf
  rw [F.pro] at he; cases he
  obtain ⟨func, hfunc, hbody⟩ := F.body
  obtain ⟨owner, proj, dimpl, res, hk⟩ := body?_some hbody
  obtain ⟨fr₀, G₀, s₀, w₀, hent, hG₀, hk₀, hblk, hst0, hinv, hrel₀⟩ :=
    enter_soundB (allowCap := !B.isEmpty) (host := specHost regionLen creations) (I := I) hfunc hk F.entry
      (ha.forCall hs.heapReq) (fun hne _ => hec hne) hp hrel.forCall rfl (fun _ => F.fid)
  have hbd₀ : budgetOf B r.symbol > 0 → G₀.req0 + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget := fun hpos => by
    have hreq0 : G₀.req0 = hs.heapReq := hG₀.2.2.2.2.1
    have hreqHs : hs.heapReq ≤ G.req0 + G.spent := hrel.req
    have hlt := hbd hpos
    omega
  obtain ⟨hret, hhalt⟩ := ihr r sh s.cells.size G₀ s₀ w₀ fr₀ rest hsh rfl hbd₀ (.inl ⟨rfl, hblk, hst0, hinv⟩) hrel₀
  refine ⟨fun vals hs' heq => ?_, fun out heq hq => ?_⟩
  · obtain ⟨v, G_out, s', w', fr', hG, hsp_out, hk', hsteps, hatr, hv, hrel'⟩ := hret vals hs' heq
    have hGall : G.forCall G.frozen hs.heapReq ≤ G_out := W.le_trans hG₀ hG
    refine ⟨G.afterCall G_out, v, s', w',
          ⟨hGall.1, hGall.2.1, hGall.2.2.1, rfl, rfl, Nat.le_add_right _ _, hGall.2.2.2.2.2.2⟩,
          by simp [W.afterCall]; exact hsp_out, hk₀.trans hk' hG₀.2.2.2.1,
          ⟨fr₀, s₀, w₀, fr', hent, hsteps, hatr⟩,
          ValRel.worldFields (G := G_out) (G' := G.afterCall G_out) rfl rfl hGall.2.2.2.1.symm rfl _ hv,
          hrel.afterCall hrel' hGall.2.2.2.2.1 hGall.2.2.2.1⟩
  · obtain ⟨e, ⟨m, s', w', hsteps, hx⟩, hm⟩ := hhalt out heq hq
    exact ⟨e, .inr ⟨fr₀, s₀, w₀, m, s', w', hent, hsteps, hx⟩, hm⟩

/-- A run of a function `checkFnB` accepts, by the run of its blocks: read statement by statement
    (`shapeFunc_sound`), or recognized whole (`libFunc_sound`). -/
theorem FuncMotive.mk {B : Budgets} {P : Program} {S : HSection} {fns : List FnRec} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {g : String} {f : HFunc} {e : HBlock} {env : HEnv}
    {vs : List Fe.Sonatina.H.Val} {hs : Fe.Sonatina.H.State} {o : FOut}
    (hf : S.module.func? g = some f) (he : f.blocks.head? = some e)
    (hp : bindVals S.module.structs {} f.params vs = some env) (hr : ExecBlocks S I f env none e.id hs o)
    (ihr : BlocksMotive B P S fns regionLen creations I f env none e.id hs o) :
    FuncMotive B P S fns regionLen creations I g vs hs o := by
  intro r fid G s w args effects rest hchk hfid hg hbd ha hec hrel
  subst hg
  rcases checkFnB_cases hchk with ⟨sh, hsh⟩ | hlib
  · exact shapeFunc_sound hsh hfid hf he hp ihr hbd ha hec hrel
  · exact libFunc_sound hlib hfid hbd ha hec hrel (.mk hf he hp hr)


/-- **`funcSim`, by mutual induction on H's derivations**: a run of a function `checkFn` accepts, a run of its blocks
    from its prologue or its one block, and a run of that block's statements from a statement boundary, each give the
    spec's steps (`FuncMotive`, `BlocksMotive`, `BodyMotive`), every record of `fns` accepted with `fns` (`checkFns`).
    A call's callee runs in a part of the caller's derivation, so its hypothesis is the induction's, whatever calls
    whom among `fns`. -/
theorem funcSim_all {B : Budgets} {P : Program} {fns : List FnRec} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {S : HSection} {g : String} {vs : List Fe.Sonatina.H.Val} {st : Fe.Sonatina.H.State}
    {out : FOut} (hall : checkFnsB B P S.module fns = true) (h : ExecFunc S I g vs st out) :
    FuncMotive B P S fns regionLen creations I g vs st out := by
  refine ExecFunc.rec
    (motive_1 := fun env stmts hs o _ => BodyMotive B S.module.structs P fns regionLen creations I env stmts hs o)
    (motive_2 := fun f env prev id hs o _ => BlocksMotive B P S fns regionLen creations I f env prev id hs o)
    (motive_3 := fun g vs hs o _ => FuncMotive B P S fns regionLen creations I g vs hs o)
    ?nil ?step ?exit ?ub ?alloca ?objAlloc ?malloc ?exhausted ?call ?callHalt ?goto ?ret ?halt ?bodyHalt ?mk h
  case nil =>
    intro env hs
    refine ⟨fun _ => rfl, ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail hsp2 hb hbi hrel _ _
    cases head with
    | div hd => cases hst
    | op2 h2 => cases hst
    | slot2 s2 => cases hst
    | obj2 o2 => cases hst
    | split2 sp2 => cases hst
    | stateWalk sw =>
      have hne := hbi.2.2.2.1
      simp only [bodyHeadInsts] at hst
      exact absurd (List.append_eq_nil_iff.mp hst.symm).1 hne
    | nil =>
      cases tail with
      | some stg =>
        have hne := stg.tailInsts_ne_nil
        simp only [tailInsts] at hst
        cases hfm : segs.flatMap (·.2) ++ stg.tailInsts with
        | nil => exact absurd (List.append_eq_nil_iff.mp hfm).2 hne
        | cons _ _ => rw [hfm] at hst; cases hst
      | none =>
        simp only [tailInsts, List.append_nil] at hst
        exact BodyPost.ofSim (segs0_run (segs_nil hst) hok hal hb hbi hrel)
  case step =>
    intro env env' i is hs hs' vals o hi hbv _ ih
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail hsp2 hb hbi hrel hbd hq
    refine body_split_cont hst hok hal htail hsp2 hb hbi hrel hbd
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel (by rw [← heqi]; exact InstRun.step (S := S) (I := I) hi hbv))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel (by rw [← heqi]; exact InstRun.step (S := S) (I := I) hi hbv))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.step (S := S) (I := I) hi hbv))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.step (S := S) (I := I) hi hbv))
      (fun sp2 hh heqi his hval hinv hat hrel' => by
        obtain ⟨-, hcc⟩ := HeadSplit2.step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel'
          (by rw [← heqi]; exact InstRun.step (S := S) (I := I) hi hbv)
        obtain ⟨hr1, hinv1', hg1, hnr1, hnh1⟩ := hcc env' hs' rfl
        exact ⟨ih.1 his, hr1, hinv1', hg1, hnr1, hnh1⟩)
      (fun hBW hmyW hremW hvalW hrel₁ _ => by
        rw [← hmyW, ← hBW]
        exact HeadStateWalk.stepInst hremW hvalW hrel₁ (.step hi hbv))
      (fun h1 hinv₁ hat hrel₁ _ => stmt1_sound h1 hinv₁ hat hrel₁ (.step hi hbv))
      (fun h1 hinv₁ _ hrel₁ => stmt2_step1 h1 hinv₁ hrel₁ hi hbv)
      (fun stg hh ht ht2 hfm heqi his G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ => by
        have hokS := (htail stg ht).1
        have hsp := splitTail_step (host := specHost regionLen creations) (rest := rest) hokS ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.step (S := S) (I := I) hi hbv)
        obtain ⟨-, hcc⟩ := hsp
        obtain ⟨hr1, hinv1', hg1, hnr1, hnh1⟩ := hcc env' hs' rfl
        exact ⟨ih.1 his, hinv1', hr1, hg1, hnr1, hnh1⟩)
      (fun stg i2 hh ht hi2 hfm heqi his G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ => by
        have hokS := (htail stg ht).1
        rw [heqi] at hi hbv
        exact splitCheckIndex2_step1 hokS hi2 hinv₁ hi hbv) ih hq
  case exit =>
    intro env i is hs e hi
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail hsp2 hb hbi hrel _ _
    exact body_split_halt hst hok hal htail hsp2 hb hbi hrel
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel (by rw [← heqi]; exact InstRun.exit (S := S) (I := I) hi))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel (by rw [← heqi]; exact InstRun.exit (S := S) (I := I) hi))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.exit (S := S) (I := I) hi))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.exit (S := S) (I := I) hi))
      (fun sp2 hh heqi hval hinv hat hrel' =>
        (HeadSplit2.step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel'
          (by rw [← heqi]; exact InstRun.exit (S := S) (I := I) hi)).1 _ rfl)
      (fun hBW hmyW hremW hvalW hrel₁ _ => by
        cases HeadStateWalk.stepInst hremW hvalW hrel₁ (InstRun.exit (S := S) (I := I) hi) with
        | done _ hsim => exact hsim)
      (fun h1 hinv₁ hat hrel₁ _ => stmt1_sound h1 hinv₁ hat hrel₁ (.exit hi))
      (fun h1 hinv₁ hrel₁ => stmt2_noHalt h1 hinv₁ hrel₁ (.exit hi))
      (fun stg hh ht ht2 heqi G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ =>
        (splitTail_step (host := specHost regionLen creations) (rest := rest) (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.exit (S := S) (I := I) hi)).1 _ rfl)
      (fun stg i2 hh ht hi2 heqi G₁ s₁ w₁ fr₁ _ _ _ => by
        obtain ⟨_, _, cop', lhs', rhs', htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hi
        simp only [Fe.Sonatina.H.stepInst] at hi
        rcases he1 : evalOp env lhs' with _ | v1
        · rw [he1] at hi; simp at hi
        · rw [he1] at hi
          by_cases hs1 : v1.isScalar
          · simp only [hs1, ↓reduceIte] at hi
            rcases he2 : evalOp env rhs' with _ | v2
            · rw [he2] at hi; simp at hi
            · rw [he2] at hi
              by_cases hs2 : v2.isScalar
              · simp only [hs2, ↓reduceIte] at hi
                by_cases hbits : v1.bits = v2.bits <;> simp [hbits] at hi
              · simp [hs2] at hi
          · simp [hs1] at hi)
  case ub =>
    intro env i is hs hi
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail hsp2 hb hbi hrel _ _
    exact body_split_halt hst hok hal htail hsp2 hb hbi hrel
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel (by rw [← heqi]; exact InstRun.ub (S := S) (I := I) hi))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel (by rw [← heqi]; exact InstRun.ub (S := S) (I := I) hi))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.ub (S := S) (I := I) hi))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.ub (S := S) (I := I) hi))
      (fun sp2 hh heqi hval hinv hat hrel' =>
        (HeadSplit2.step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel'
          (by rw [← heqi]; exact InstRun.ub (S := S) (I := I) hi)).1 _ rfl)
      (fun hBW hmyW hremW hvalW hrel₁ _ => by
        cases HeadStateWalk.stepInst hremW hvalW hrel₁ (InstRun.ub (S := S) (I := I) hi) with
        | done _ hsim => exact hsim)
      (fun h1 hinv₁ hat hrel₁ _ => stmt1_sound h1 hinv₁ hat hrel₁ (.ub hi))
      (fun h1 hinv₁ hrel₁ => stmt2_noHalt h1 hinv₁ hrel₁ (.ub hi))
      (fun stg hh ht ht2 heqi G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ =>
        (splitTail_step (host := specHost regionLen creations) (rest := rest) (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.ub (S := S) (I := I) hi)).1 _ rfl)
      (fun stg i2 hh ht hi2 heqi G₁ s₁ w₁ fr₁ _ _ _ => by
        obtain ⟨_, _, cop', lhs', rhs', htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hi
        simp only [Fe.Sonatina.H.stepInst] at hi
        rcases he1 : evalOp env lhs' with _ | v1
        · rw [he1] at hi; simp at hi
        · rw [he1] at hi
          by_cases hs1 : v1.isScalar
          · simp only [hs1, ↓reduceIte] at hi
            rcases he2 : evalOp env rhs' with _ | v2
            · rw [he2] at hi; simp at hi
            · rw [he2] at hi
              by_cases hs2 : v2.isScalar
              · simp only [hs2, ↓reduceIte] at hi
                by_cases hbits : v1.bits = v2.bits <;> simp [hbits] at hi
              · simp [hs2] at hi
          · simp [hs1] at hi)
  case alloca =>
    intro env env' i is hs ty n addr fresh o hsi hn ha hf hbv _ ih
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail hsp2 hb hbi hrel hbd hq
    refine body_split_cont hst hok hal htail hsp2 hb hbi hrel hbd
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.alloca (S := S) (I := I) hsi hn ha hf hbv))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.alloca (S := S) (I := I) hsi hn ha hf hbv))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.alloca (S := S) (I := I) hsi hn ha hf hbv))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.alloca (S := S) (I := I) hsi hn ha hf hbv))
      (fun sp2 _ heqi _ _ _ _ _ => by rw [heqi] at hsi; simp [HeadSplit2.inst] at hsi)
      (fun hBW hmyW hremW hvalW hrel₁ _ => by
        rw [← hmyW, ← hBW]
        exact HeadStateWalk.stepInst hremW hvalW hrel₁ (.alloca hsi hn ha hf hbv))
      (fun h1 hinv₁ hat hrel₁ _ => stmt1_sound h1 hinv₁ hat hrel₁ (.alloca hsi hn ha hf hbv))
      (fun h1 _ _ _ => by rcases stmt2_i1_pure h1 with ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, _, heqi⟩ <;> (rw [heqi] at hsi; simp at hsi))
      (fun stg hh ht ht2 hfm heqi his G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ => by
        obtain ⟨-, hcc⟩ := splitTail_step (host := specHost regionLen creations) (rest := rest) (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.alloca (S := S) (I := I) hsi hn ha hf hbv)
        obtain ⟨hr1, hinv1', hg1, hnr1, hnh1⟩ := hcc env' (hs.alloc .alloca n addr fresh) rfl
        exact ⟨ih.1 his, hinv1', hr1, hg1, hnr1, hnh1⟩)
      (fun stg i2 _ ht hi2 _ heqi _ _ _ _ _ _ _ _ => by
        obtain ⟨_, _, _, _, _, htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hsi; simp at hsi) ih hq
  case objAlloc =>
    intro env env' i is hs ty n addr fresh o hsi hn ha hf hbv _ ih
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail hsp2 hb hbi hrel hbd hq
    refine body_split_cont hst hok hal htail hsp2 hb hbi hrel hbd
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.objAlloc (S := S) (I := I) hsi hn ha hf hbv))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.objAlloc (S := S) (I := I) hsi hn ha hf hbv))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.objAlloc (S := S) (I := I) hsi hn ha hf hbv))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.objAlloc (S := S) (I := I) hsi hn ha hf hbv))
      (fun sp2 _ heqi _ _ _ _ _ => by rw [heqi] at hsi; simp [HeadSplit2.inst] at hsi)
      (fun hBW hmyW hremW hvalW hrel₁ _ => by
        rw [← hmyW, ← hBW]
        exact HeadStateWalk.stepInst hremW hvalW hrel₁ (.objAlloc hsi hn ha hf hbv))
      (fun h1 hinv₁ hat hrel₁ _ => stmt1_sound h1 hinv₁ hat hrel₁ (.objAlloc hsi hn ha hf hbv))
      (fun h1 _ _ _ => by rcases stmt2_i1_pure h1 with ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, _, heqi⟩ <;> (rw [heqi] at hsi; simp at hsi))
      (fun stg hh ht ht2 hfm heqi his G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ => by
        obtain ⟨-, hcc⟩ := splitTail_step (host := specHost regionLen creations) (rest := rest) (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.objAlloc (S := S) (I := I) hsi hn ha hf hbv)
        obtain ⟨hr1, hinv1', hg1, hnr1, hnh1⟩ := hcc env' (hs.allocObj n addr fresh) rfl
        exact ⟨ih.1 his, hinv1', hr1, hg1, hnr1, hnh1⟩)
      (fun stg i2 _ ht hi2 _ heqi _ _ _ _ _ _ _ _ => by
        obtain ⟨_, _, _, _, _, htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hsi; simp at hsi) ih hq
  case malloc =>
    intro env env' i is hs op v addr fresh o hsi hv hsc hbud ha hf hbv _ ih
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail hsp2 hb hbi hrel hbd hq
    refine body_split_cont hst hok hal htail hsp2 hb hbi hrel hbd
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.malloc (S := S) (I := I) hsi hv hsc hbud ha hf hbv))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.malloc (S := S) (I := I) hsi hv hsc hbud ha hf hbv))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.malloc (S := S) (I := I) hsi hv hsc hbud ha hf hbv))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.malloc (S := S) (I := I) hsi hv hsc hbud ha hf hbv))
      (fun sp2 _ heqi _ _ _ _ _ => by rw [heqi] at hsi; simp [HeadSplit2.inst] at hsi)
      (fun hBW hmyW hremW hvalW hrel₁ _ => by
        rw [← hmyW, ← hBW]
        exact HeadStateWalk.stepInst hremW hvalW hrel₁ (.malloc hsi hv hsc hbud ha hf hbv))
      (fun h1 hinv₁ hat hrel₁ _ => stmt1_sound h1 hinv₁ hat hrel₁ (.malloc hsi hv hsc hbud ha hf hbv))
      (fun h1 _ _ _ => by rcases stmt2_i1_pure h1 with ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, _, heqi⟩ <;> (rw [heqi] at hsi; simp at hsi))
      (fun stg hh ht ht2 hfm heqi his G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ => by
        obtain ⟨-, hcc⟩ := splitTail_step (host := specHost regionLen creations) (rest := rest) (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.malloc (S := S) (I := I) hsi hv hsc hbud ha hf hbv)
        obtain ⟨hr1, hinv1', hg1, hnr1, hnh1⟩ := hcc env'
          { hs.alloc .malloc (hs.word v) addr fresh with
            heapReq := hs.heapReq + Fe.Sonatina.H.align32 (hs.word v) } rfl
        exact ⟨ih.1 his, hinv1', hr1, hg1, hnr1, hnh1⟩)
      (fun stg i2 _ ht hi2 _ heqi _ _ _ _ _ _ _ _ => by
        obtain ⟨_, _, _, _, _, htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hsi; simp at hsi) ih hq
  case exhausted =>
    intro env i is hs op v hsi hv hsc hbud
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail hsp2 hb hbi hrel _ _
    exact body_split_halt hst hok hal htail hsp2 hb hbi hrel
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.exhausted (S := S) (I := I) hsi hv hsc hbud))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.exhausted (S := S) (I := I) hsi hv hsc hbud))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.exhausted (S := S) (I := I) hsi hv hsc hbud))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.exhausted (S := S) (I := I) hsi hv hsc hbud))
      (fun sp2 _ heqi _ _ _ _ => by rw [heqi] at hsi; simp [HeadSplit2.inst] at hsi)
      (fun hBW hmyW hremW hvalW hrel₁ _ => by
        cases HeadStateWalk.stepInst hremW hvalW hrel₁ (InstRun.exhausted (S := S) (I := I) hsi hv hsc hbud) with
        | done _ hsim => exact hsim)
      (fun h1 hinv₁ hat hrel₁ _ => stmt1_sound h1 hinv₁ hat hrel₁ (InstRun.exhausted (S := S) hsi hv hsc hbud))
      (fun h1 _ _ => by rcases stmt2_i1_pure h1 with ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, _, heqi⟩ <;> (rw [heqi] at hsi; simp at hsi))
      (fun stg hh ht ht2 heqi G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ =>
        (splitTail_step (host := specHost regionLen creations) (rest := rest) (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.exhausted (S := S) (I := I) hsi hv hsc hbud)).1 _ rfl)
      (fun stg i2 _ ht hi2 heqi _ _ _ _ _ _ _ => by
        obtain ⟨_, _, _, _, _, htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hsi; simp at hsi)
  case call =>
    intro env env' i is hs hs' callee args vs vals o hsi ha hcall hbv _ ihc ih
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail hsp2 hb hbi hrel hbd hq
    refine body_split_cont hst hok hal htail hsp2 hb hbi hrel hbd
      (fun hd _ heqi => by rw [heqi] at hsi; simp [HeadDiv.inst] at hsi)
      (fun h2 _ heqi => by rw [heqi] at hsi; simp [HeadOp2.inst] at hsi)
      (fun s2 _ heqi => by rw [heqi] at hsi; cases hsk : s2.kind <;> simp [HeadSlot2.inst, hsk] at hsi)
      (fun o2 _ heqi => by rw [heqi] at hsi; simp [HeadObj2.inst] at hsi)
      (fun sp2 _ heqi _ _ _ _ _ => by rw [heqi] at hsi; simp [HeadSplit2.inst] at hsi)
      (fun {sw rem' G₁ s₁ w₁ fr₁} hBW hmyW hremW hvalW hrel₁ hreq₁ => by
        have hcf := HeadStateWalk.call_facts hremW hsi hvalW
        have hspG := hvalW.2.2.2.1
        have hbdC : budgetOf B callee > 0 → G₁.req0 + G₁.spent + budgetOf B callee < Fe.Sonatina.H.heapBudget := fun hpos => by
          rw [hBW, hmyW] at hcf
          have hposR : budgetOf B r.symbol > 0 := by omega
          have hlt := hbd hposR
          omega
        have hcr : CalleeRetB sw.B P (specHost regionLen creations) I fns callee vs G₁ s₁ w₁ vals hs' := by
          rw [hBW]; exact calleeRetB (fun _ => rfl) hall ihc hrel₁ hbdC
        rw [← hmyW, ← hBW]
        exact HeadStateWalk.stepCall hremW hsi ha hcall hbv hcr hvalW)
      (fun {a₁ a₂ st G₁ s₁ w₁ fr₁} h1 hinv₁ hat hrel₁ hreq₁ => by
        have hc := stmt1_call h1 hsi
        have hle := (callOkB_spec hc hsi).1
        have hspG := hinv₁.spent
        have hbdC : budgetOf B callee > 0 → G₁.req0 + G₁.spent + budgetOf B callee < Fe.Sonatina.H.heapBudget := fun hpos => by
          have hposR : budgetOf B r.symbol > 0 := by omega
          have hlt := hbd hposR
          omega
        exact call_soundB hc hinv₁ hat hsi ha (calleeRetB id hall ihc hrel₁ hbdC) hbv)
      (fun h1 _ _ _ => by rcases stmt2_i1_pure h1 with ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, _, heqi⟩ <;> (rw [heqi] at hsi; simp at hsi))
      (fun stg _ _ _ _ heqi _ _ _ _ _ _ _ _ => by
        rw [heqi] at hsi
        rcases stg with ⟨_, _, _, _, _, _, _, k, _, _, _⟩
        cases k <;> simp [SplitStage.tailInst] at hsi)
      (fun stg i2 _ ht hi2 _ heqi _ _ _ _ _ _ _ _ => by
        obtain ⟨_, _, _, _, _, htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hsi; simp at hsi) ih hq
  case callHalt =>
    intro env i is hs callee args vs o hsi ha hcall ihc
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hok hal htail hsp2 hb hbi hrel hbd hq
    exact body_split_halt hst hok hal htail hsp2 hb hbi hrel
      (fun hd _ heqi => by rw [heqi] at hsi; simp [HeadDiv.inst] at hsi)
      (fun h2 _ heqi => by rw [heqi] at hsi; simp [HeadOp2.inst] at hsi)
      (fun s2 _ heqi => by rw [heqi] at hsi; cases hsk : s2.kind <;> simp [HeadSlot2.inst, hsk] at hsi)
      (fun o2 _ heqi => by rw [heqi] at hsi; simp [HeadObj2.inst] at hsi)
      (fun sp2 _ heqi _ _ _ _ => by rw [heqi] at hsi; simp [HeadSplit2.inst] at hsi)
      (fun {sw rem' G₁ s₁ w₁ fr₁} hBW hmyW hremW hvalW hrel₁ hreq₁ => by
        have hcf := HeadStateWalk.call_facts hremW hsi hvalW
        have hspG := hvalW.2.2.2.1
        have hbdC : budgetOf B callee > 0 → G₁.req0 + G₁.spent + budgetOf B callee < Fe.Sonatina.H.heapBudget := fun hpos => by
          rw [hBW, hmyW] at hcf
          have hposR : budgetOf B r.symbol > 0 := by omega
          have hlt := hbd hposR
          omega
        exact HeadStateWalk.stepCallHalt hremW hsi ha hcall (calleeHaltB (fun _ => rfl) hall ihc hrel₁ hbdC) (hq _ rfl) hvalW)
      (fun {a₁ a₂ st G₁ s₁ w₁ fr₁} h1 hinv₁ hat hrel₁ hreq₁ => by
        have hc := stmt1_call h1 hsi
        have hle := (callOkB_spec hc hsi).1
        have hspG := hinv₁.spent
        have hbdC : budgetOf B callee > 0 → G₁.req0 + G₁.spent + budgetOf B callee < Fe.Sonatina.H.heapBudget := fun hpos => by
          have hposR : budgetOf B r.symbol > 0 := by omega
          have hlt := hbd hposR
          omega
        exact callHalt_soundB hc hinv₁ hat hsi ha (calleeHaltB id hall ihc hrel₁ hbdC) (hq _ rfl))
      (fun h1 _ _ => by rcases stmt2_i1_pure h1 with ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, _, heqi⟩ <;> (rw [heqi] at hsi; simp at hsi))
      (fun stg _ _ _ heqi _ _ _ _ _ _ _ => by
        rw [heqi] at hsi
        rcases stg with ⟨_, _, _, _, _, _, _, k, _, _, _⟩
        cases k <;> simp [SplitStage.tailInst] at hsi)
      (fun stg i2 _ ht hi2 heqi _ _ _ _ _ _ _ => by
        obtain ⟨_, _, _, _, _, htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hsi; simp at hsi)
  case goto =>
    intro f env env₁ env₂ prev id dest hs hs₂ blk o hb he hbody ht hr ihb ihr r sh base G s w fr rest hsh hf hbd hpre
      hrel
    have F := shapeFacts hsh
    subst hf
    rcases hpre with ⟨rfl, hentry, hst0, hinv⟩ | ⟨cs, hcs, rfl, hblk, hst0, hinv⟩ |
        ⟨cs, hcs, hcc⟩ | ⟨cs, hcs, hdm⟩ | ⟨hk, hlook, hx⟩
    · rw [block?_head F.pro] at hb
      cases hb
      rw [enter_noPhis F.proPhis] at he
      cases he
      obtain ⟨env', hs', hout, hag, hw, hh, hsz, hbl⟩ := deadObjsIn_run F.proBody hbody
      cases hout
      obtain ⟨b0, hb0, hn0, hterm, hb0p, -, hle⟩ := F.b0
      rw [hterm] at ht
      simp only [stepTerm, TRes.goto.injEq] at ht
      subst ht
      have hrel' : StRel G s w hs₂ := hrel.keepBlocks hw hh hsz hbl
      exact ihr r sh base G s w fr rest hsh rfl hbd
        (.inr (.inl ⟨b0, hb0, rfl, hentry.trans hn0.symm, hst0, fun env₁ he₁ => by
          rw [enter_noPhis hb0p] at he₁
          cases he₁
          exact (hinv.bindDead fun k hk => hag k (deadObjsIn_params F.proBody k hk)).weaken hle⟩)) hrel'
    · have CF := F.chains cs hcs
      rw [CF.entryBU] at hb
      cases hb
      have hInv1 := hinv env₁ he
      rcases CF.assertOrLinked with ⟨allocLen, msg, hA, _, _, _, _, _, hokA, hexit⟩ | ⟨hnoA, hlinkAll⟩
      · have hbudA : hs.heapReq + Fe.Sonatina.H.align32 allocLen < Fe.Sonatina.H.heapBudget := by
          have hposA := assertMsgBlockOk_pos hokA
          have hspLe := F.spentLe cs hcs
          rw [hexit] at hspLe
          dsimp only at hspLe
          have hposR : budgetOf B r.symbol > 0 := by omega
          have hlt := hbd hposR
          have hreq := hrel.req
          have hspG : G.spent ≤ cs.base.spent := hInv1.spent
          omega
        have hres := (assertMsgBlock_sound hokA hbudA).2 env₂ hs₂ (.goto dest) hbody ht
        cases hres
      · cases hstgs : cs.stages with
      | nil =>
        have hlink := hlinkAll; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨hu_eq, hbU_eq, hto, hb_eq, -, hts, htok⟩ := hlink
        rw [hbU_eq] at ht
        obtain ⟨hmap, hflat⟩ := segsOf_spec hts
        have hflat' : cs.entryBU.body = cs.tailSegs.flatMap (·.2) := by
          simpa [← hto, ← hbU_eq] using hflat
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          exact CF.sts_drop hnoA (pre := []) (by simpa using hstgs.symm) hlink0 j st (by rw [← hmap]; exact hj)
        have hpost := ihb.2 sh.body r cs.blkN .nil cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by simpa [tailInsts] using hflat') htok hal (fun _ h => by cases h)
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [← hb_eq]; exact hInv1) hrel hbd (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel'⟩ := hpost.toSim
        obtain ⟨h1, h2, h3⟩ := stepTerm_goto ht
        have heq_len : fr'.stmt = cs.blkN.statements.size := by
          have hst_len := CF.stmtList_eq hnoA
          rw [carried_eq h1 h2 h3] at hst_len
          have hlen_stmt := congrArg List.length hst_len
          simp only [ChainSh.stmtList, Array.length_toList] at hlen_stmt
          rw [← stageStmtCount_eq_stmtList_len, hstgs] at hlen_stmt
          rw [hst₁, hst0]; simpa [segsStepCount, stageStmtCount] using hlen_stmt
        have hat : AtTerm fr' cs.blkN := ⟨hinv'.body ▸ hinv'.flags, hinv'.body ▸ hb'.symm ▸ hblk ▸ CF.blkN,
          Array.getElem?_eq_none (Nat.le_of_eq heq_len.symm), hinv'.work⟩
        obtain ⟨ct, hct, fr'', hdu, hblk'', hst'', hstep, hinvT⟩ :=
          chain_term_goto (host := specHost regionLen creations) (rest := rest) (w := w')
            (F.terms cs hcs) hnoA (fun ct hct => ⟨(F.chains ct hct).blkN, (F.chains ct hct).phisOk⟩) hat hinv' ht
        subst hdu
        obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr'' rest hsh rfl (fun hpos => hG.2.2.2.2.1 ▸ hbd hpos)
          (.inr (.inl ⟨ct, hct, rfl, hblk'', hst'', fun env₁ h => hinvT S.module.structs env₁ (by rw [← hu_eq]; exact h)⟩)) hrel'
        refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
        · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
          exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk' hG.2.2.2.1, hsteps.trans (.step hstep hsteps'),
            hatr, hv, hrel''⟩
        · obtain ⟨e, ⟨m, s'', w'', hst''', hx⟩, hm⟩ := hhalt out heq hq
          exact ⟨e, ⟨m, s'', w'', hsteps.trans (.step hstep hst'''), hx⟩, hm⟩
      | cons stg suf' =>
        have hlink := hlinkAll; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨hu_eq, hbU_eq, hpos_eq, hb_eq, -, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          hbUNext, hphis', hnh, hmid, hlink'⟩ := hlink
        have hbU_body : stg.bU.body = stg.preSegs.flatMap (·.2) ++ stg.tailInsts := by
          rw [← hdrop, hpos_eq]; simp
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          apply CF.sts_drop hnoA (pre := []) (by simpa using hstgs.symm) hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs .nil]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          rw [hst0]
          apply CF.sts_drop hnoA (pre := []) (by simpa using hstgs.symm) hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        have hpost := ihb.2 sh.body r cs.blkN .nil stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by rw [hbU_eq] at hbU_body; simpa [tailInsts] using hbU_body) hpreOk hal htail
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [hb_eq]; exact hInv1) hrel hbd (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel', hspTgt⟩ := hpost
        obtain ⟨hat₁, hgt, -, -⟩ := hspTgt stg rfl
        have htgt := hgt dest (by rw [hbU_eq]; exact ht)
        rcases htgt with ⟨hk', hlook, hx⟩ | hm
        · obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr' rest hsh rfl (fun hpos => hG.2.2.2.2.1 ▸ hbd hpos)
            (.inr (.inr (.inr (.inr ⟨hk', hlook, hx⟩)))) hrel'
          refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
          · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
            exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1, hsteps.trans hsteps', hatr, hv, hrel''⟩
          · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
            exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
        · cases hkS : stg.kind with
          | checkedArith | checkIndex =>
            simp only [hkS] at hm
            obtain ⟨rfl, fr₂, hsteps₂, hb₂, hn₂, hinv₂⟩ := hm
            have hnh' : stg.nextPos = 0 := by simpa [SplitStage.nextHeadInst?, hkS] using hnh
            obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr₂ rest hsh rfl (fun hpos => hG.2.2.2.2.1 ▸ hbd hpos)
              (.inr (.inr (.inl ⟨cs, hcs, hnoA, [stg], suf', none, stg.nextU, bUNext, stg.nextPos,
                stg.postExit, remSts, by simpa using hstgs.symm, hlink', rfl, hb₂.trans (hb'.trans hblk), hphis',
                by rw [hn₂, hst₁, segsStepCount, hst0]; simp [stageStmtCount], hnh', hinv₂⟩))) hrel'
            refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
            · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
              exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1,
                (hsteps.trans hsteps₂).trans hsteps', hatr, hv, hrel''⟩
            · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
              exact ⟨e, ⟨m, s'', w'', (hsteps.trans hsteps₂).trans hst''', hx'⟩, hm⟩
          | divRem =>
            simp only [hkS] at hm
            obtain ⟨hd', rfl, hu_eq, hst_eq, hpe_eq, hpo_eq, hnh_inst, hinv_pre, hval'⟩ := hm
            simp only [hnh_inst] at hnh
            obtain ⟨hb0, hnp1⟩ := hnh
            obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr' rest hsh rfl (fun hpos => hG.2.2.2.2.1 ▸ hbd hpos)
              (.inr (.inr (.inl ⟨cs, hcs, hnoA, [stg], suf', some hd', stg.nextU, bUNext, stg.nextPos,
                stg.postExit, remSts, by simpa using hstgs.symm, hlink', rfl, hb'.trans hblk, hphis',
                by rw [hst₁, segsStepCount, hst0]; simp [stageStmtCount],
                hnp1, hu_eq, hpo_eq, hpe_eq ▸ hinv', hval', hst_eq ▸ hat₁, hb0⟩))) hrel'
            refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
            · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
              exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1, hsteps.trans hsteps', hatr, hv, hrel''⟩
            · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
              exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
          | divChecked =>
            simp only [hkS] at hm
            obtain ⟨dm, rfl, hmu, hbm, hnu, hst_eq, hpe_eq, hpo_eq, hinv_pre, hval'⟩ := hm
            have hbMid : sh.f.block? dm.midU = some dm.bMid := by simpa [hkS, hmu, hbm] using hmid
            have hnp0 : stg.nextPos = 0 := by simpa [SplitStage.nextHeadInst?, hkS] using hnh
            obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr' rest hsh rfl (fun hpos => hG.2.2.2.2.1 ▸ hbd hpos)
              (.inr (.inr (.inr (.inl ⟨cs, hcs, [], stg, suf', dm, remSts, bUNext, by simpa using hstgs.symm,
                ⟨rfl, rfl, rfl, rfl, hu_eq ▸ hbU_eq ▸ CF.entryBU, hpreOk, hdrop, hspOk, remSts, bUNext,
                  rfl, hbUNext, hphis', hnh, hmid, hlink'⟩,
                rfl, hbMid, hnu, hst_eq, hpe_eq, hpo_eq, hnp0, hphis', hbUNext,
                hb'.trans hblk, by rw [hst₁, segsStepCount, hst0]; simp [stageStmtCount],
                hst_eq ▸ hat₁, hpe_eq ▸ hinv', hval'⟩)))) hrel'
            refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
            · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
              exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1, hsteps.trans hsteps', hatr, hv, hrel''⟩
            · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
              exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
    · -- ChainCont (case 3): identical to ChainEntry except bU.phis = []
      obtain ⟨hnoA, pre, suf, hd, u, bU, pos, a, sts, hpp, hlink, rfl, hblk, hphis, hst0, hhd⟩ := hcc
      have CF := F.chains cs hcs
      rw [hlink.block?] at hb; cases hb
      rw [enter_noPhis hphis] at he; cases he
      have hlink0 := hlink
      cases suf with
      | nil =>
        obtain ⟨rfl, rfl, rfl, rfl, _, hts, htok⟩ := hlink
        obtain ⟨hmap, hflat⟩ := segsOf_spec hts
        have hbody_eq := chain_nil_body_eq (hd := hd) hflat
          (fun h => by rw [h] at hhd; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv B S.module.structs P fns sh.body r cs.blkN G s base fr env cs.tailBase (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          exact CF.sts_drop hnoA hpp hlink0 j st (by rw [← hmap]; exact hj)
        have hpost := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) htok hal (fun _ h => by cases h)
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel hbd (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel'⟩ := hpost.toSim
        obtain ⟨h1, h2, h3⟩ := stepTerm_goto ht
        have heq_len : fr'.stmt = cs.blkN.statements.size := by
          have hst_len := CF.stmtList_eq hnoA
          rw [carried_eq h1 h2 h3] at hst_len
          have hlen_stmt := congrArg List.length hst_len
          simp only [ChainSh.stmtList, Array.length_toList] at hlen_stmt
          rw [← stageStmtCount_eq_stmtList_len, ← hpp] at hlen_stmt
          have hst_sum : fr.stmt + segsStepCount cs.tailSegs (BodyHead.ofDiv hd) = stageStmtCount pre + cs.tailSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [hst₁, hst_sum]
          simpa [stageStmtCount] using hlen_stmt
        have hat : AtTerm fr' cs.blkN := ⟨hinv'.body ▸ hinv'.flags, hinv'.body ▸ hb'.symm ▸ hblk ▸ CF.blkN,
          Array.getElem?_eq_none (Nat.le_of_eq heq_len.symm), hinv'.work⟩
        obtain ⟨ct, hct, fr'', hdu, hblk'', hst'', hstep, hinvT⟩ :=
          chain_term_goto (host := specHost regionLen creations) (rest := rest) (w := w')
            (F.terms cs hcs) hnoA (fun ct hct => ⟨(F.chains ct hct).blkN, (F.chains ct hct).phisOk⟩) hat hinv' ht
        subst hdu
        obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr'' rest hsh rfl (fun hpos => hG.2.2.2.2.1 ▸ hbd hpos)
          (.inr (.inl ⟨ct, hct, rfl, hblk'', hst'', hinvT S.module.structs⟩)) hrel'
        refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
        · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
          exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk' hG.2.2.2.1, hsteps.trans (.step hstep hsteps'),
            hatr, hv, hrel''⟩
        · obtain ⟨e, ⟨m, s'', w'', hst''', hx⟩, hm⟩ := hhalt out heq hq
          exact ⟨e, ⟨m, s'', w'', hsteps.trans (.step hstep hst'''), hx⟩, hm⟩
      | cons stg suf' =>
        obtain ⟨rfl, rfl, hpos_eq, rfl, hfb, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          hbUNext, hphis', hnh, hmid, hlink'⟩ := hlink
        have hbody_eq := chain_cons_body_eq (hd := hd) hdrop
          (fun h => by rw [h] at hhd; rw [hpos_eq]; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨by rw [hpos_eq]; exact hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv B S.module.structs P fns sh.body r cs.blkN G s base fr env stg.base (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          apply CF.sts_drop hnoA hpp hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd)]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          have : fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd) = stageStmtCount pre + stg.preSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [this]
          apply CF.sts_drop hnoA hpp hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        have hpost := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) hpreOk hal htail
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel hbd (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel', hspTgt⟩ := hpost
        obtain ⟨hat₁, hgt, -, -⟩ := hspTgt stg rfl
        have htgt := hgt dest ht
        have hst₁' : fr'.stmt = stageStmtCount pre + stg.preSegs.length := by
          cases hd <;> simp [segsStepCount] at hst0 hst₁ <;> omega
        rcases htgt with ⟨hk', hlook, hx⟩ | hm
        · obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr' rest hsh rfl (fun hpos => hG.2.2.2.2.1 ▸ hbd hpos)
            (.inr (.inr (.inr (.inr ⟨hk', hlook, hx⟩)))) hrel'
          refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
          · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
            exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1, hsteps.trans hsteps', hatr, hv, hrel''⟩
          · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
            exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
        · cases hkS : stg.kind with
          | checkedArith | checkIndex =>
            simp only [hkS] at hm
            obtain ⟨rfl, fr₂, hsteps₂, hb₂, hn₂, hinv₂⟩ := hm
            have hnh' : stg.nextPos = 0 := by simpa [SplitStage.nextHeadInst?, hkS] using hnh
            obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr₂ rest hsh rfl (fun hpos => hG.2.2.2.2.1 ▸ hbd hpos)
              (.inr (.inr (.inl ⟨cs, hcs, hnoA, pre ++ [stg], suf', none, stg.nextU, bUNext, stg.nextPos,
                stg.postExit, remSts, by simpa using hpp, hlink', rfl, hb₂.trans (hb'.trans hblk), hphis',
                by rw [hn₂, hst₁', stageStmtCount_snoc]; simp [Nat.add_assoc], hnh', hinv₂⟩))) hrel'
            refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
            · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
              exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1,
                (hsteps.trans hsteps₂).trans hsteps', hatr, hv, hrel''⟩
            · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
              exact ⟨e, ⟨m, s'', w'', (hsteps.trans hsteps₂).trans hst''', hx'⟩, hm⟩
          | divRem =>
            simp only [hkS] at hm
            obtain ⟨hd', rfl, hu_eq, hst_eq, hpe_eq, hpo_eq, hnh_inst, hinv_pre, hval'⟩ := hm
            simp only [hnh_inst] at hnh
            obtain ⟨hb0, hnp1⟩ := hnh
            obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr' rest hsh rfl (fun hpos => hG.2.2.2.2.1 ▸ hbd hpos)
              (.inr (.inr (.inl ⟨cs, hcs, hnoA, pre ++ [stg], suf', some hd', stg.nextU, bUNext, stg.nextPos,
                stg.postExit, remSts, by simpa using hpp, hlink', rfl, hb'.trans hblk, hphis',
                by rw [hst₁', stageStmtCount_snoc]; simp [Nat.add_assoc],
                hnp1, hu_eq, hpo_eq, hpe_eq ▸ hinv', hval', hst_eq ▸ hat₁, hb0⟩))) hrel'
            refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
            · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
              exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1, hsteps.trans hsteps', hatr, hv, hrel''⟩
            · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
              exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
          | divChecked =>
            simp only [hkS] at hm
            obtain ⟨dm, rfl, hmu, hbm, hnu, hst_eq, hpe_eq, hpo_eq, hinv_pre, hval'⟩ := hm
            have hbMid : sh.f.block? dm.midU = some dm.bMid := by simpa [hkS, hmu, hbm] using hmid
            have hnp0 : stg.nextPos = 0 := by simpa [SplitStage.nextHeadInst?, hkS] using hnh
            obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr' rest hsh rfl (fun hpos => hG.2.2.2.2.1 ▸ hbd hpos)
              (.inr (.inr (.inr (.inl ⟨cs, hcs, pre, stg, suf', dm, remSts, bUNext, hpp,
                ⟨rfl, rfl, rfl, rfl, hfb, hpreOk, hdrop, hspOk, remSts, bUNext,
                  rfl, hbUNext, hphis', hnh, hmid, hlink'⟩,
                rfl, hbMid, hnu, hst_eq, hpe_eq, hpo_eq, hnp0, hphis', hbUNext,
                hb'.trans hblk, hst₁', hst_eq ▸ hat₁, hpe_eq ▸ hinv', hval'⟩)))) hrel'
            refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
            · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
              exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1, hsteps.trans hsteps', hatr, hv, hrel''⟩
            · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
              exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
    · -- DivMidAt (case 4)
      obtain ⟨pre, stg, suf, dm, remSts, bUNext, hpp, hlink, rfl, hbMid, hnu, hst_eq, hpe_eq, hpo_eq,
        hnp0, hphis, hbUNext, hblk, hfr_stmt, hat, hinv, hval⟩ := hdm
      rw [hbMid] at hb; cases hb
      have hmPhis : dm.bMid.phis = [] := divMid_phis hval
      rw [enter_noPhis hmPhis] at he; cases he
      obtain ⟨_, hcont⟩ := divMid_step hinv hval hat hrel hbody
      obtain ⟨hrel₂, hgt, -, -⟩ := hcont env₂ hs₂ rfl
      rcases hgt dest ht with ⟨rfl, hx⟩ | ⟨rfl, fr', hsteps, hb', hn', hinv'⟩
      · have hpan := divMid_panic hval
        exact ihr r sh base G s w fr rest hsh rfl hbd (.inr (.inr (.inr (.inr ⟨.panic 0x11, hpan, hx⟩)))) hrel₂
      · obtain ⟨_, _, _, _, _, _, _, _, remSts', bUNext', hsts', hbUNext', hphis', _, _, hlink'⟩ := hlink
        rw [hbUNext] at hbUNext'; cases hbUNext'
        obtain ⟨hret, hhalt⟩ := ihr r sh base G s w fr' rest hsh rfl hbd
          (.inr (.inr (.inl ⟨cs, hcs, (F.chains cs hcs).noAssert_of_mem (stg := stg) (by rw [← hpp]; simp), pre ++ [stg], suf, none, stg.nextU, bUNext, stg.nextPos, stg.postExit,
            remSts', by simpa using hpp, hlink', hnu, hb'.trans hblk, hphis,
            by simp [hn', hfr_stmt, stageStmtCount_snoc, Nat.add_assoc], hnp0, hpo_eq ▸ hinv'⟩))) hrel₂
        refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
        · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
          exact ⟨v, G'', s'', w'', fr'', hG', hsp', hk', hsteps.trans hsteps', hatr, hv, hrel''⟩
        · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
          exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
    · -- Helper block (case 5)
      obtain ⟨bH, hbH, hphis, hbody_nil, hterm⟩ := helpersOk_lookup F.helpers hlook
      rw [hbH] at hb; cases hb
      exact absurd ht ((helperTerm_noGoto (I := I) (env := env₂) (hs := hs₂) hterm).1 dest)
  case ret =>
    intro f env env₁ env₂ prev id hs hs₂ blk vals hb he hbody ht ihb r sh base G s w fr rest hsh hf hbd hpre hrel
    have F := shapeFacts hsh
    subst hf
    refine ⟨fun vals' hs' heq => ?_, fun out heq _ => (by cases heq)⟩
    cases heq
    rcases hpre with ⟨rfl, -, -, -⟩ | ⟨cs, hcs, rfl, hblk, hst0, hinv⟩ |
        ⟨cs, hcs, hcc⟩ | ⟨cs, hcs, hdm⟩ | ⟨hk, hlook, hx⟩
    · rw [block?_head F.pro] at hb; cases hb
      obtain ⟨b0, -, -, hterm, -⟩ := F.b0
      rw [hterm] at ht; simp [stepTerm] at ht
    · have CF := F.chains cs hcs
      rw [CF.entryBU] at hb; cases hb
      have hInv1 := hinv env₁ he
      rcases CF.assertOrLinked with ⟨allocLen, msg, hA, _, _, _, _, _, hokA, hexit⟩ | ⟨hnoA, hlinkAll⟩
      · have hbudA : hs.heapReq + Fe.Sonatina.H.align32 allocLen < Fe.Sonatina.H.heapBudget := by
          have hposA := assertMsgBlockOk_pos hokA
          have hspLe := F.spentLe cs hcs
          rw [hexit] at hspLe
          dsimp only at hspLe
          have hposR : budgetOf B r.symbol > 0 := by omega
          have hlt := hbd hposR
          have hreq := hrel.req
          have hspG : G.spent ≤ cs.base.spent := hInv1.spent
          omega
        have hres := (assertMsgBlock_sound hokA hbudA).2 env₂ hs₂ (.ret vals) hbody ht
        cases hres
      · cases hstgs : cs.stages with
      | nil =>
        have hlink := hlinkAll; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨-, hbU_eq, hto, hb_eq, -, hts, htok⟩ := hlink
        rw [hbU_eq] at ht
        obtain ⟨hmap, hflat⟩ := segsOf_spec hts
        have hflat' : cs.entryBU.body = cs.tailSegs.flatMap (·.2) := by
          simpa [← hto, ← hbU_eq] using hflat
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          exact CF.sts_drop hnoA (pre := []) (by simpa using hstgs.symm) hlink0 j st (by rw [← hmap]; exact hj)
        have hpost := ihb.2 sh.body r cs.blkN .nil cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by simpa [tailInsts] using hflat') htok hal (fun _ h => by cases h)
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [← hb_eq]; exact hInv1) hrel hbd (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel'⟩ := hpost.toSim
        obtain ⟨ops, hU⟩ := stepTerm_ret ht
        have heq_len : fr'.stmt = cs.blkN.statements.size := by
          have hst_len := CF.stmtList_eq hnoA
          rw [carried_eq (by rw [hU]; intro _ _ h; cases h) (by rw [hU]; intro _ _ h; cases h)
            (by rw [hU]; intro _ h; cases h)] at hst_len
          have hlen_stmt := congrArg List.length hst_len
          simp only [ChainSh.stmtList, Array.length_toList] at hlen_stmt
          rw [← stageStmtCount_eq_stmtList_len, hstgs] at hlen_stmt
          rw [hst₁, hst0]; simpa [segsStepCount, stageStmtCount] using hlen_stmt
        have hat : AtTerm fr' cs.blkN := ⟨hinv'.body ▸ hinv'.flags, hinv'.body ▸ hb'.symm ▸ hblk ▸ CF.blkN,
          Array.getElem?_eq_none (Nat.le_of_eq heq_len.symm), hinv'.work⟩
        obtain ⟨v, hret, hv⟩ := term_sound (chain_term_ret (F.terms cs hcs) hnoA ht) hinv'
          (by rw [hb', hblk]; exact CF.blkN) hat.stmt ht
        exact ⟨v, G', s', w', fr', hG, Nat.le_trans hinv'.spent (F.spentLe cs hcs), hk, hsteps, hret, hv, hrel'⟩
      | cons stg suf' =>
        have hlink := hlinkAll; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨-, hbU_eq, hpos_eq, hb_eq, -, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          _, _, _, _, _⟩ := hlink
        have hbU_body : stg.bU.body = stg.preSegs.flatMap (·.2) ++ stg.tailInsts := by
          rw [← hdrop, hpos_eq]; simp
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          apply CF.sts_drop hnoA (pre := []) (by simpa using hstgs.symm) hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs .nil]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          rw [hst0]
          apply CF.sts_drop hnoA (pre := []) (by simpa using hstgs.symm) hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        have hpost := ihb.2 sh.body r cs.blkN .nil stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by rw [hbU_eq] at hbU_body; simpa [tailInsts] using hbU_body) hpreOk hal htail
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [hb_eq]; exact hInv1) hrel hbd (fun _ h => by cases h)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hspTgt⟩ := hpost
        exact absurd (by rw [hbU_eq]; exact ht) ((hspTgt stg rfl).2.2.1 vals)
    · obtain ⟨hnoA, pre, suf, hd, u, bU, pos, a, sts, hpp, hlink, rfl, hblk, hphis, hst0, hhd⟩ := hcc
      have CF := F.chains cs hcs
      rw [hlink.block?] at hb; cases hb
      rw [enter_noPhis hphis] at he; cases he
      have hlink0 := hlink
      cases suf with
      | nil =>
        obtain ⟨rfl, rfl, rfl, rfl, -, hts, htok⟩ := hlink
        obtain ⟨hmap, hflat⟩ := segsOf_spec hts
        have hbody_eq := chain_nil_body_eq (hd := hd) hflat
          (fun h => by rw [h] at hhd; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv B S.module.structs P fns sh.body r cs.blkN G s base fr env cs.tailBase (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          exact CF.sts_drop hnoA hpp hlink0 j st (by rw [← hmap]; exact hj)
        have hpost := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) htok hal (fun _ h => by cases h)
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel hbd (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel'⟩ := hpost.toSim
        obtain ⟨ops, hU⟩ := stepTerm_ret ht
        have heq_len : fr'.stmt = cs.blkN.statements.size := by
          have hst_len := CF.stmtList_eq hnoA
          rw [carried_eq (by rw [hU]; intro _ _ h; cases h) (by rw [hU]; intro _ _ h; cases h)
            (by rw [hU]; intro _ h; cases h)] at hst_len
          have hlen_stmt := congrArg List.length hst_len
          simp only [ChainSh.stmtList, Array.length_toList] at hlen_stmt
          rw [← stageStmtCount_eq_stmtList_len, ← hpp] at hlen_stmt
          have hst_sum : fr.stmt + segsStepCount cs.tailSegs (BodyHead.ofDiv hd) = stageStmtCount pre + cs.tailSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [hst₁, hst_sum]
          simpa [stageStmtCount] using hlen_stmt
        have hat : AtTerm fr' cs.blkN := ⟨hinv'.body ▸ hinv'.flags, hinv'.body ▸ hb'.symm ▸ hblk ▸ CF.blkN,
          Array.getElem?_eq_none (Nat.le_of_eq heq_len.symm), hinv'.work⟩
        obtain ⟨v, hret, hv⟩ := term_sound (chain_term_ret (F.terms cs hcs) hnoA ht) hinv'
          (by rw [hb', hblk]; exact CF.blkN) hat.stmt ht
        exact ⟨v, G', s', w', fr', hG, Nat.le_trans hinv'.spent (F.spentLe cs hcs), hk, hsteps, hret, hv, hrel'⟩
      | cons stg suf' =>
        obtain ⟨rfl, rfl, hpos_eq, rfl, -, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          _, _, _, _, _⟩ := hlink
        have hbody_eq := chain_cons_body_eq (hd := hd) hdrop
          (fun h => by rw [h] at hhd; rw [hpos_eq]; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨by rw [hpos_eq]; exact hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv B S.module.structs P fns sh.body r cs.blkN G s base fr env stg.base (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          apply CF.sts_drop hnoA hpp hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd)]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          have : fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd) = stageStmtCount pre + stg.preSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [this]
          apply CF.sts_drop hnoA hpp hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        have hpost := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) hpreOk hal htail
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel hbd (fun _ h => by cases h)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hspTgt⟩ := hpost
        exact absurd ht ((hspTgt stg rfl).2.2.1 vals)
    · obtain ⟨_, _, _, dm, _, _, _, _, rfl, hbMid, _, _, _, _, _, _, _, _, _, hat, hinv, hval⟩ := hdm
      rw [hbMid] at hb; cases hb
      rw [enter_noPhis (divMid_phis hval)] at he; cases he
      exact absurd ht (((divMid_step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel hbody).2 env₂ hs₂ rfl).2.2.1 vals)
    · obtain ⟨bH, hbH, hphis, -, hterm⟩ := helpersOk_lookup F.helpers hlook
      rw [hbH] at hb; cases hb
      exact absurd ht ((helperTerm_noGoto (I := I) (env := env₂) (hs := hs₂) hterm).2 vals)
  case halt =>
    intro f env env₁ env₂ prev id hs hs₂ blk o hb he hbody ht ihb r sh base G s w fr rest hsh hf hbd hpre hrel
    have F := shapeFacts hsh
    subst hf
    refine ⟨fun vals hs' heq => (by cases heq), fun out heq hq => ?_⟩
    cases heq
    rcases hpre with ⟨rfl, -, -, -⟩ | ⟨cs, hcs, rfl, hblk, hst0, hinv⟩ |
        ⟨cs, hcs, hcc⟩ | ⟨cs, hcs, hdm⟩ | ⟨hk, hlook, hx⟩
    · rw [block?_head F.pro] at hb; cases hb
      obtain ⟨b0, -, -, hterm, -⟩ := F.b0
      rw [hterm] at ht; simp [stepTerm] at ht
    · have CF := F.chains cs hcs
      rw [CF.entryBU] at hb; cases hb
      have hInv1 := hinv env₁ he
      rcases CF.assertOrLinked with ⟨allocLen, msg, hA, _, _, _, hstmts, hterm, hokA, hexit⟩ | ⟨hnoA, hlinkAll⟩
      · have hbudA : hs.heapReq + Fe.Sonatina.H.align32 allocLen < Fe.Sonatina.H.heapBudget := by
          have hposA := assertMsgBlockOk_pos hokA
          have hspLe := F.spentLe cs hcs
          rw [hexit] at hspLe
          dsimp only at hspLe
          have hposR : budgetOf B r.symbol > 0 := by omega
          have hlt := hbd hposR
          have hreq := hrel.req
          have hspG : G.spent ≤ cs.base.spent := hInv1.spent
          omega
        have hres := (assertMsgBlock_sound hokA hbudA).2 env₂ hs₂ (.halt o) hbody ht
        cases hres
        have hat : AtTerm fr cs.blkN := ⟨hInv1.body ▸ hInv1.flags, hInv1.body ▸ hblk ▸ CF.blkN,
          by simp [hst0, hstmts], hInv1.work⟩
        refine ⟨.revert (Fe.Sem.assertData msg), ⟨⟨fr :: rest⟩, s, w, Steps.refl _ _ _,
          stepExits_assertMsg P (specHost regionLen creations) I hat hterm⟩,
          ⟨.revert (Fe.Sem.assertData msg), rfl, .revert _⟩⟩
      · cases hstgs : cs.stages with
      | nil =>
        have hlink := hlinkAll; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨-, hbU_eq, hto, hb_eq, -, hts, htok⟩ := hlink
        rw [hbU_eq] at hbody ht
        obtain ⟨hmap, hflat⟩ := segsOf_spec hts
        have hflat' : cs.entryBU.body = cs.tailSegs.flatMap (·.2) := by
          simpa [← hto, ← hbU_eq] using hflat
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          exact CF.sts_drop hnoA (pre := []) (by simpa using hstgs.symm) hlink0 j st (by rw [← hmap]; exact hj)
        have hpost := ihb.2 sh.body r cs.blkN .nil cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by simpa [tailInsts] using hflat') htok hal (fun _ h => by cases h)
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [← hb_eq]; exact hInv1) hrel hbd (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel'⟩ := hpost.toSim
        have hlen_eq : fr'.stmt = (carried cs.blkN cs.exitBU.term).length := by
          have hlen_stmt := congrArg List.length (CF.stmtList_eq hnoA)
          simp only [ChainSh.stmtList] at hlen_stmt
          rw [← stageStmtCount_eq_stmtList_len, hstgs] at hlen_stmt
          rw [hst₁, hst0]; simpa [segsStepCount, stageStmtCount] using hlen_stmt
        obtain ⟨e, ⟨m, s'', w'', hst'', hx⟩, hm⟩ := chain_term_haltB (host := specHost regionLen creations)
          (rest := rest) (w := w') (F.terms cs hcs) hnoA hbody ht hinv' (by rw [hb', hblk]; exact CF.blkN)
          hlen_eq hq hrel'
        exact ⟨e, ⟨m, s'', w'', hsteps.trans hst'', hx⟩, hm⟩
      | cons stg suf' =>
        have hlink := hlinkAll; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨-, hbU_eq, hpos_eq, hb_eq, -, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          _, _, _, _, _⟩ := hlink
        have hbU_body : stg.bU.body = stg.preSegs.flatMap (·.2) ++ stg.tailInsts := by
          rw [← hdrop, hpos_eq]; simp
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          apply CF.sts_drop hnoA (pre := []) (by simpa using hstgs.symm) hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs .nil]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          rw [hst0]
          apply CF.sts_drop hnoA (pre := []) (by simpa using hstgs.symm) hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        have hpost := ihb.2 sh.body r cs.blkN .nil stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by rw [hbU_eq] at hbU_body; simpa [tailInsts] using hbU_body) hpreOk hal htail
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [hb_eq]; exact hInv1) hrel hbd (fun _ h => by cases h)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hspTgt⟩ := hpost
        exact absurd (by rw [hbU_eq]; exact ht) ((hspTgt stg rfl).2.2.2 o)
    · obtain ⟨hnoA, pre, suf, hd, u, bU, pos, a, sts, hpp, hlink, rfl, hblk, hphis, hst0, hhd⟩ := hcc
      have CF := F.chains cs hcs
      rw [hlink.block?] at hb; cases hb
      rw [enter_noPhis hphis] at he; cases he
      have hlink0 := hlink
      cases suf with
      | nil =>
        obtain ⟨rfl, rfl, rfl, rfl, -, hts, htok⟩ := hlink
        obtain ⟨hmap, hflat⟩ := segsOf_spec hts
        have hbody_eq := chain_nil_body_eq (hd := hd) hflat
          (fun h => by rw [h] at hhd; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv B S.module.structs P fns sh.body r cs.blkN G s base fr env cs.tailBase (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          exact CF.sts_drop hnoA hpp hlink0 j st (by rw [← hmap]; exact hj)
        have hpost := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) htok hal (fun _ h => by cases h)
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel hbd (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel'⟩ := hpost.toSim
        have hlen_eq : fr'.stmt = (carried cs.blkN cs.exitBU.term).length := by
          have hlen_stmt := congrArg List.length (CF.stmtList_eq hnoA)
          simp only [ChainSh.stmtList] at hlen_stmt
          rw [← stageStmtCount_eq_stmtList_len, ← hpp, List.append_nil] at hlen_stmt
          have hst_sum : fr.stmt + segsStepCount cs.tailSegs (BodyHead.ofDiv hd) = stageStmtCount pre + cs.tailSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [hst₁, hst_sum]
          exact hlen_stmt
        obtain ⟨e, ⟨m, s'', w'', hst'', hx⟩, hm⟩ := chain_term_haltB (host := specHost regionLen creations)
          (rest := rest) (w := w') (F.terms cs hcs) hnoA hbody ht hinv' (by rw [hb', hblk]; exact CF.blkN)
          hlen_eq hq hrel'
        exact ⟨e, ⟨m, s'', w'', hsteps.trans hst'', hx⟩, hm⟩
      | cons stg suf' =>
        obtain ⟨rfl, rfl, hpos_eq, rfl, -, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          _, _, _, _, _⟩ := hlink
        have hbody_eq := chain_cons_body_eq (hd := hd) hdrop
          (fun h => by rw [h] at hhd; rw [hpos_eq]; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨by rw [hpos_eq]; exact hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv B S.module.structs P fns sh.body r cs.blkN G s base fr env stg.base (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          apply CF.sts_drop hnoA hpp hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd)]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          have : fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd) = stageStmtCount pre + stg.preSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [this]
          apply CF.sts_drop hnoA hpp hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        have hpost := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) hpreOk hal htail
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel hbd (fun _ h => by cases h)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hspTgt⟩ := hpost
        exact absurd ht ((hspTgt stg rfl).2.2.2 o)
    · obtain ⟨_, _, _, dm, _, _, _, _, rfl, hbMid, _, _, _, _, _, _, _, _, _, hat, hinv, hval⟩ := hdm
      rw [hbMid] at hb; cases hb
      rw [enter_noPhis (divMid_phis hval)] at he; cases he
      exact absurd ht (((divMid_step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel hbody).2 env₂ hs₂ rfl).2.2.2 o)
    · obtain ⟨bH, hbH, hphis, hbody_nil, hterm⟩ := helpersOk_lookup F.helpers hlook
      rw [hbH] at hb; cases hb
      rw [enter_noPhis hphis] at he; cases he
      rw [hbody_nil] at hbody; cases hbody
      obtain ⟨o', ho', hm⟩ := helper_stepTerm (I := I) (env := env) (hs := hs) hterm
      rw [ho'] at ht; cases ht
      exact ⟨hk.specExit, ⟨_, s, w, .refl _ _ _, hx⟩, hm⟩
  case bodyHalt =>
    intro f env env₁ prev id hs blk o hb he hbody ihb r sh base G s w fr rest hsh hf hbd hpre hrel
    have F := shapeFacts hsh
    subst hf
    refine ⟨fun vals hs' heq => (by cases heq), fun out heq hq => ?_⟩
    cases heq
    rcases hpre with ⟨rfl, -, -, -⟩ | ⟨cs, hcs, rfl, hblk, hst0, hinv⟩ |
        ⟨cs, hcs, hcc⟩ | ⟨cs, hcs, hdm⟩ | ⟨hk, hlook, _⟩
    · rw [block?_head F.pro] at hb; cases hb
      rw [enter_noPhis F.proPhis] at he; cases he
      obtain ⟨_, _, hout, -⟩ := deadObjsIn_run F.proBody hbody
      cases hout
    · have CF := F.chains cs hcs
      rw [CF.entryBU] at hb; cases hb
      have hInv1 := hinv env₁ he
      rcases CF.assertOrLinked with ⟨allocLen, msg, hA, _, _, _, _, _, hokA, hexit⟩ | ⟨hnoA, hlinkAll⟩
      · have hbudA : hs.heapReq + Fe.Sonatina.H.align32 allocLen < Fe.Sonatina.H.heapBudget := by
          have hposA := assertMsgBlockOk_pos hokA
          have hspLe := F.spentLe cs hcs
          rw [hexit] at hspLe
          dsimp only at hspLe
          have hposR : budgetOf B r.symbol > 0 := by omega
          have hlt := hbd hposR
          have hreq := hrel.req
          have hspG : G.spent ≤ cs.base.spent := hInv1.spent
          omega
        exact False.elim ((assertMsgBlock_sound hokA hbudA).1 o hbody)
      · cases hstgs : cs.stages with
      | nil =>
        have hlink := hlinkAll; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨-, hbU_eq, hto, hb_eq, -, hts, htok⟩ := hlink
        obtain ⟨hmap, hflat⟩ := segsOf_spec hts
        have hflat' : cs.entryBU.body = cs.tailSegs.flatMap (·.2) := by
          simpa [← hto, ← hbU_eq] using hflat
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          exact CF.sts_drop hnoA (pre := []) (by simpa using hstgs.symm) hlink0 j st (by rw [← hmap]; exact hj)
        exact (ihb.2 sh.body r cs.blkN .nil cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by simpa [tailInsts] using hflat') htok hal (fun _ h => by cases h)
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [← hb_eq]; exact hInv1) hrel hbd (fun _ _ => hq)).toSim
      | cons stg suf' =>
        have hlink := hlinkAll; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨-, hbU_eq, hpos_eq, hb_eq, -, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          _, _, _, _, _⟩ := hlink
        have hbU_body : stg.bU.body = stg.preSegs.flatMap (·.2) ++ stg.tailInsts := by
          rw [← hdrop, hpos_eq]; simp
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          apply CF.sts_drop hnoA (pre := []) (by simpa using hstgs.symm) hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs .nil]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          rw [hst0]
          apply CF.sts_drop hnoA (pre := []) (by simpa using hstgs.symm) hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        exact ihb.2 sh.body r cs.blkN .nil stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by rw [hbU_eq] at hbU_body; simpa [tailInsts] using hbU_body) hpreOk hal htail
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [hb_eq]; exact hInv1) hrel hbd (fun _ _ => hq)
    · obtain ⟨hnoA, pre, suf, hd, u, bU, pos, a, sts, hpp, hlink, rfl, hblk, hphis, hst0, hhd⟩ := hcc
      have CF := F.chains cs hcs
      rw [hlink.block?] at hb; cases hb
      rw [enter_noPhis hphis] at he; cases he
      have hlink0 := hlink
      cases suf with
      | nil =>
        obtain ⟨rfl, rfl, rfl, rfl, -, hts, htok⟩ := hlink
        obtain ⟨hmap, hflat⟩ := segsOf_spec hts
        have hbody_eq := chain_nil_body_eq (hd := hd) hflat
          (fun h => by rw [h] at hhd; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv B S.module.structs P fns sh.body r cs.blkN G s base fr env cs.tailBase (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          exact CF.sts_drop hnoA hpp hlink0 j st (by rw [← hmap]; exact hj)
        exact (ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) htok hal (fun _ h => by cases h)
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel hbd (fun _ _ => hq)).toSim
      | cons stg suf' =>
        obtain ⟨rfl, rfl, hpos_eq, rfl, -, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          _, _, _, _, _⟩ := hlink
        have hbody_eq := chain_cons_body_eq (hd := hd) hdrop
          (fun h => by rw [h] at hhd; rw [hpos_eq]; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨by rw [hpos_eq]; exact hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv B S.module.structs P fns sh.body r cs.blkN G s base fr env stg.base (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          apply CF.sts_drop hnoA hpp hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd)]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          have : fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd) = stageStmtCount pre + stg.preSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [this]
          apply CF.sts_drop hnoA hpp hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        exact ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) hpreOk hal htail
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel hbd (fun _ _ => hq)
    · obtain ⟨_, _, _, dm, _, _, _, _, rfl, hbMid, _, _, _, _, _, _, _, _, _, hat, hinv, hval⟩ := hdm
      rw [hbMid] at hb; cases hb
      rw [enter_noPhis (divMid_phis hval)] at he; cases he
      exact False.elim ((divMid_step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel hbody).1 o rfl)
    · obtain ⟨bH, hbH, hphis, hbody_nil, -⟩ := helpersOk_lookup F.helpers hlook
      rw [hbH] at hb; cases hb
      rw [enter_noPhis hphis] at he; cases he
      rw [hbody_nil] at hbody; cases hbody
  case mk =>
    intro name vs hs f e env o hf he hp hr ihr
    exact .mk hf he hp hr ihr

/-! ## The statements -/

/-- Budgeted function simulation (`FuncSimB`): like `FuncSim`, under a static allocation budget `budgetOf B r.symbol`
    (assuming `W.req0 + W.spent + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget` whenever `budgetOf B r.symbol > 0`), with
    `ArgsRelB`, `QuietB`, and `W'.spent ≤ W.spent + budgetOf B r.symbol`. -/
def FuncSimB (B : Budgets) (P : Program) (U : HModule) (r : FnRec) : Prop :=
  ∀ (S : HSection), S.module = U → ∀ (f : FuncId), r.func? = some f →
  ∀ (regionLen : Nat) (creations : List (String × ByteArray)) (I : ExecutionEnv) (vs : List Fe.Sonatina.H.Val)
    (st : Fe.Sonatina.H.State) (out : FOut), ExecFunc S I r.symbol vs st out →
  ∀ (W : W) (s : InterpState) (w : World) (args : Array Value) (effects : Array (Nat × Ref)) (rest : List Frame),
    (budgetOf B r.symbol > 0 → W.req0 + W.spent + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget) →
    ArgsRelB W s r args effects vs → (!B.isEmpty = true → ErasedCapsRel P r args) → StRel W s w st →
    (∀ vals st', out = .ret vals st' → ∃ W' v s' w', W ≤ W' ∧ W'.spent ≤ W.spent + budgetOf B r.symbol ∧
        CellsKeep s.cells.size s s' W W' ∧
        ReturnsTo P (specHost regionLen creations) I f args effects rest s w v s' w' ∧
        ValRel W' s' r.ret v vals.head? ∧ StRel W' s' w' st') ∧
    (∀ o, out = .halt o → QuietB rest → ∃ e, ExitsWith P (specHost regionLen creations) I f args effects rest s w e ∧
        OutMatches o e)

/-- Budgeted `funcSim` (`funcSimB`). -/
theorem funcSimB {B : Budgets} {P : Program} {S : HSection} {fns : List FnRec} {r : FnRec} {f : FuncId}
    (hall : checkFnsB B P S.module fns = true) (hc : checkFnB B P S.module fns r = true) (hf : r.func? = some f)
    {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {vs : List Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {out : FOut} (h : ExecFunc S I r.symbol vs st out) {G : W} {s : InterpState}
    {w : World} {args : Array Value} {effects : Array (Nat × Ref)} {rest : List Frame}
    (hbd : budgetOf B r.symbol > 0 → G.req0 + G.spent + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget)
    (ha : ArgsRelB G s r args effects vs) (hec : !B.isEmpty = true → ErasedCapsRel P r args) (hs : StRel G s w st) :
    (∀ vals st', out = .ret vals st' → ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
        CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I f args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' st') ∧
    (∀ o, out = .halt o → QuietB rest → ∃ e, ExitsWith P (specHost regionLen creations) I f args effects rest s w e ∧
        OutMatches o e) :=
  funcSim_all (regionLen := regionLen) (creations := creations) hall h r f G s w args effects rest hc hf rfl hbd ha hec hs

/-- Budgeted checker soundness (`checkFn_soundB`). -/
theorem checkFn_soundB {B : Budgets} {P : Program} {U : HModule} {fs : List FnRec} {r : FnRec}
    (hc : checkFnsB B P U fs = true) (hr : r ∈ fs) : FuncSimB B P U r := by
  intro S hS f hf regionLen creations I vs st out h W s w args effects rest hbd ha hec hs
  subst hS
  exact funcSimB hc (List.all_eq_true.mp hc r hr) hf h hbd ha hec hs

/-- One U function simulates one normalized body (§3.1): every run of the function `r.symbol` of any section whose
    module is `U`, on U values related to a spec call's arguments, from related states, is matched by fe-spec's call of
    the body `f` on the EVM host, under any caller frames `rest`: a return by the call's return of a related value, in a
    ghost world as large, the cells there were before the call kept, the states related after; a halt, under quiet
    caller frames (`Quiet`), by an exit of the call it matches (never `ub`, never `exhausted`). -/
def FuncSim (P : Program) (U : HModule) (r : FnRec) : Prop :=
  ∀ (S : HSection), S.module = U → ∀ (f : FuncId), r.func? = some f →
  ∀ (regionLen : Nat) (creations : List (String × ByteArray)) (I : ExecutionEnv) (vs : List Fe.Sonatina.H.Val)
    (st : Fe.Sonatina.H.State) (out : FOut), ExecFunc S I r.symbol vs st out →
  ∀ (W : W) (s : InterpState) (w : World) (args : Array Value) (effects : Array (Nat × Ref)) (rest : List Frame),
    ArgsRel W s r args effects vs → StRel W s w st →
    (∀ vals st', out = .ret vals st' → ∃ W' v s' w', W ≤ W' ∧ CellsKeep s.cells.size s s' W W' ∧
        ReturnsTo P (specHost regionLen creations) I f args effects rest s w v s' w' ∧
        ValRel W' s' r.ret v vals.head? ∧ StRel W' s' w' st') ∧
    (∀ o, out = .halt o → Quiet rest → ∃ e, ExitsWith P (specHost regionLen creations) I f args effects rest s w e ∧
        OutMatches o e)

/-- **`funcSim`**: the function a plan `checkFn` accepts simulates its body, every record of `fns` accepted with
    `fns`. -/
theorem funcSim {P : Program} {S : HSection} {fns : List FnRec} {r : FnRec} {f : FuncId}
    (hall : checkFns P S.module fns = true) (hc : checkFn P S.module fns r = true) (hf : r.func? = some f)
    {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {vs : List Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {out : FOut} (h : ExecFunc S I r.symbol vs st out) {G : W} {s : InterpState}
    {w : World} {args : Array Value} {effects : Array (Nat × Ref)} {rest : List Frame}
    (ha : ArgsRel G s r args effects vs) (hs : StRel G s w st) :
    (∀ vals st', out = .ret vals st' → ∃ G' v s' w', G ≤ G' ∧ CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I f args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' st') ∧
    (∀ o, out = .halt o → Quiet rest → ∃ e, ExitsWith P (specHost regionLen creations) I f args effects rest s w e ∧
        OutMatches o e) := by
  have hallB : checkFnsB [] P S.module fns = true := by
    rw [checkFnsB, List.all_eq_true]
    intro r' hr'
    have h' := List.all_eq_true.mp hall r' hr'
    simp [checkFnB, checkFn, shapeOf] at h' ⊢
    exact .inl (.inl (.inl (.inl h')))
  have hcB : checkFnB [] P S.module fns r = true := by
    simp [checkFnB, checkFn, shapeOf] at hc ⊢
    exact .inl (.inl (.inl (.inl hc)))
  have hres := funcSimB (B := []) (regionLen := regionLen) (creations := creations) (rest := rest) hallB hcB hf h
    (fun hpos => by simp [budgetOf] at hpos) ha.toB (fun h => by simp at h) hs
  exact ⟨fun vals st' heq => let ⟨G', v, s', w', hG, _, hk, hret, hv, hrel⟩ := hres.1 vals st' heq;
      ⟨G', v, s', w', hG, hk, hret, hv, hrel⟩,
    fun o heq hq => hres.2 o heq hq.toB⟩

/-- **The checker's soundness**: each plan of a set `checkFns` accepts is a simulation (`FuncSim`). -/
theorem checkFn_sound {P : Program} {U : HModule} {fs : List FnRec} {r : FnRec} (hc : checkFns P U fs = true)
    (hr : r ∈ fs) : FuncSim P U r := by
  intro S hS f hf regionLen creations I vs st out h W s w args effects rest ha hs
  subst hS
  exact funcSim hc (List.all_eq_true.mp hc r hr) hf h ha hs

end Fe.Link2
