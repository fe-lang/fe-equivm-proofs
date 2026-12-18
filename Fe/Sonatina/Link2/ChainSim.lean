import Fe.Sonatina.Link2.BodySim

/-!
# The run of a function's blocks (`funcSim`'s second motive)

`BlocksMotive` says what `ExecBlocks`'s run from a U block on gives the spec (`BlocksPost`), from each place an accepted
function's run can stand (`AtBlock`).  The cases of the induction (`Link2/FuncSim.lean`) are the theorems of the last
section, `BlocksMotive.goto`, `ret`, `halt` and `bodyHalt`.  Each enters its block (`AtBlock.enter`) and takes one
of the five kinds of block (`Entered`) to its rule, for the way the block ends:

- the prologue, `shapePrologue_run`;
- a block of a chain (`ChainAt`), its first or a later one: its statements by `ChainAt.runTail` (the chain's last block)
  or `runStage` (one that ends in a split), then its terminator by `goto_exit` (edges and phis), `goto_split`, `ret`,
  `halt`;
- the revert block of an `assert!` with a message, `assertMsg_run` (`Link2/LibFunc.lean`);
- the middle block of a checked division, `DivMidAt.run`;
- a helper block, whose exit the block before it proved.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection stepInst stepTerm bindVals evalOp IRes TRes
  ExecBody ExecBlocks ExecFunc BOut FOut)

variable {P : Program} {fns : List FnRec} {regionLen : Nat} {creations : List (String × ByteArray)}
  {I : ExecutionEnv}

/-! ## The statements of a chain -/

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
    {tailSegs : List (Statement × List HStmt)} {exit : Abs} {zeroRet : List String} {tailCut : Nat} :
    ∀ {suf : List SplitStage} {u : Nat} {bU : HBlock} {pos : Nat} {a : Abs} {sts : List Statement},
    ChainLinked B structs P f fns body r exitU exitBU tailOffset tailBase tailSegs exit zeroRet tailCut suf u bU pos a sts →
    sts = (suf.flatMap fun s => s.preSegs.map (·.1) ++ [s.splitStmt]) ++ tailSegs.map (·.1)
  | [], _, _, _, _, _, h => (segsOf_spec h.2.2.2.2.2.1).1.symm
  | stg :: suf, _, _, _, _, _, h => by
    obtain ⟨_, _, _, _, _, _, _, _, remSts, _, hsts, _, _, _, _, hlink⟩ := h
    simp [hsts, ChainLinked.sts_eq hlink]

theorem ChainLinked.block? {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {exitU : Nat} {exitBU : HBlock} {tailOffset : Nat} {tailBase : Abs}
    {tailSegs : List (Statement × List HStmt)} {exit : Abs} {zeroRet : List String} {tailCut : Nat} :
    ∀ {suf : List SplitStage} {u : Nat} {bU : HBlock} {pos : Nat} {a : Abs} {sts : List Statement},
    ChainLinked B structs P f fns body r exitU exitBU tailOffset tailBase tailSegs exit zeroRet tailCut suf u bU pos a sts →
    f.block? u = some bU
  | [], _, _, _, _, _, h => h.1 ▸ h.2.1 ▸ h.2.2.2.2.1
  | _ :: _, _, _, _, _, _, h => h.1 ▸ h.2.1 ▸ h.2.2.2.2.1

theorem ChainFacts.linked_of_none {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {cs : ChainSh} {zeroRet : List String}
    (F : ChainFacts B structs P f fns body r cs zeroRet) (hnoA : cs.assertMsgAlloc? = none) :
    ChainLinked B structs P f fns body r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs cs.exit zeroRet
      (if cs.termTag?.isSome then 1 else 0) cs.stages cs.u cs.entryBU 0 cs.base (carried cs.blkN cs.exitBU.term) := by
  rcases F.assertOrLinked with ⟨_, _, hA, -⟩ | ⟨-, hl⟩
  · rw [hnoA] at hA; cases hA
  · exact hl

theorem ChainFacts.noAssert_of_mem {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {cs : ChainSh} {stg : SplitStage} {zeroRet : List String}
    (F : ChainFacts B structs P f fns body r cs zeroRet) (h : stg ∈ cs.stages) :
    cs.assertMsgAlloc? = none := by
  rcases F.assertOrLinked with ⟨_, _, _, _, hnil, -⟩ | ⟨hnoA, -⟩
  · rw [hnil] at h; cases h
  · exact hnoA

theorem ChainFacts.stmtList_eq {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {cs : ChainSh} {zeroRet : List String}
    (F : ChainFacts B structs P f fns body r cs zeroRet) (hnoA : cs.assertMsgAlloc? = none) :
    cs.stmtList = carried cs.blkN cs.exitBU.term :=
  (ChainLinked.sts_eq (F.linked_of_none hnoA)).symm

theorem ChainFacts.sts_drop {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {cs : ChainSh} {zeroRet : List String}
    (F : ChainFacts B structs P f fns body r cs zeroRet)
    (hnoA : cs.assertMsgAlloc? = none)
    {pre suf : List SplitStage} {u : Nat} {bU : HBlock} {pos : Nat} {a : Abs} {sts : List Statement}
    (hpp : pre ++ suf = cs.stages)
    (hl : ChainLinked B structs P f fns body r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs cs.exit zeroRet
      (if cs.termTag?.isSome then 1 else 0) suf u bU pos a sts) :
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
def ChainCont (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (zeroRet : List String)
    (P : Program) (f : HFunc) (fns : List FnRec)
    (b : Body) (r : FnRec) (G : W) (s : InterpState) (base : Nat) (fr : Frame) (env : HEnv) (id : Nat) (cs : ChainSh) :
    Prop :=
  cs.assertMsgAlloc? = none ∧
  ∃ pre, ∃ suf, ∃ hd : Option HeadDiv, ∃ u bU pos a sts,
    pre ++ suf = cs.stages ∧
    ChainLinked B structs P f fns b r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs cs.exit zeroRet
      (if cs.termTag?.isSome then 1 else 0) suf u bU pos a sts ∧
    id = u ∧ fr.block = cs.n ∧ bU.phis = [] ∧
    fr.stmt + (if hd.isSome then 1 else 0) = stageStmtCount pre ∧
    match hd with
    | none => pos = 0 ∧ Inv G s base P b r fr env a
    | some d => pos = 1 ∧ d.u = u ∧ d.postExit = a ∧ Inv G s base P b r fr env d.preExit ∧
      d.Valid P b r fr env ∧ AtStmt fr cs.blkN d.st ∧ bU.body[0]? = some d.inst

/-- Middle-block state for `divChecked` inside `BlocksMotive`. -/
def DivMidAt (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (zeroRet : List String)
    (P : Program) (f : HFunc) (fns : List FnRec)
    (b : Body) (r : FnRec) (G : W) (s : InterpState) (base : Nat) (fr : Frame) (env : HEnv) (id : Nat) (cs : ChainSh) :
    Prop :=
  ∃ pre, ∃ stg, ∃ suf, ∃ dm : DivMid, ∃ remSts bUNext,
    pre ++ stg :: suf = cs.stages ∧
    ChainLinked B structs P f fns b r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs cs.exit zeroRet
      (if cs.termTag?.isSome then 1 else 0) (stg :: suf) stg.u stg.bU stg.startPos stg.base (stg.preSegs.map (·.1) ++ stg.splitStmt :: remSts) ∧
    id = dm.midU ∧ f.block? dm.midU = some dm.bMid ∧
    dm.nextU = stg.nextU ∧ dm.st = stg.splitStmt ∧ dm.preExit = stg.preExit ∧ dm.postExit = stg.postExit ∧
    stg.nextPos = 0 ∧ bUNext.phis = [] ∧ f.block? stg.nextU = some bUNext ∧
    fr.block = cs.n ∧ fr.stmt = stageStmtCount pre + stg.preSegs.length ∧
    AtStmt fr cs.blkN dm.st ∧ Inv G s base P b r fr env dm.preExit ∧ dm.Valid P b r fr env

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

/-! ## Where a run of the blocks stands -/

section Defs

variable (B : Budgets) (P : Program) (S : HSection) (fns : List FnRec) (regionLen : Nat)
  (creations : List (String × ByteArray)) (I : ExecutionEnv) (r : FnRec) (sh : Shape) (base : Nat) (rest : List Frame)

/-- The run of the function `sh` is about to enter the U block `id` from `prev`, its values `env`, the spec in the frame
    `fr`: the prologue; the first block of a chain; a later block of a chain (`ChainCont`); the middle block of a
    checked division (`DivMidAt`); or a helper block, where the spec's next step exits. -/
inductive AtBlock (env : HEnv) (prev : Option Nat) (id : Nat) (G : W) (s : InterpState) (w : World) (fr : Frame) : Prop
  | prologue (hid : id = sh.pro.id) (hblk : fr.block = sh.body.entry) (hst : fr.stmt = 0)
      (hinv : Inv G s base P sh.body r fr env (entryAbsB (!B.isEmpty) P sh.body r sh.f.params))
  | entry {cs : ChainSh} (hcs : cs ∈ sh.chains) (hid : id = cs.u) (hblk : fr.block = cs.n) (hst : fr.stmt = 0)
      (hinv : ∀ env₁, Fe.Sonatina.H.enter S.module.structs env prev cs.entryBU = some env₁ →
        Inv G s base P sh.body r fr env₁ (headAbsChain cs))
  | cont {cs : ChainSh} (hcs : cs ∈ sh.chains)
      (h : ChainCont B S.module.structs (zeroRetSyms B S.module) P sh.f fns sh.body r G s base fr env id cs)
  | divMid {cs : ChainSh} (hcs : cs ∈ sh.chains)
      (h : DivMidAt B S.module.structs (zeroRetSyms B S.module) P sh.f fns sh.body r G s base fr env id cs)
  | helper {hk : Helper} (hlook : r.helpers.lookup id = some hk)
      (hx : HelperExit P (specHost regionLen creations) I ⟨fr :: rest⟩ s w hk)

/-- The spec's run from the frame `fr` matches a return of `vals` in the state `hs'`: steps to a `return` of a related
    value, at most the function's budget spent. -/
def RetPost (G : W) (s : InterpState) (w : World) (fr : Frame) (vals : List Fe.Sonatina.H.Val)
    (hs' : Fe.Sonatina.H.State) : Prop :=
  ∃ v G' s' w' fr', G ≤ G' ∧ G'.spent ≤ budgetOf B r.symbol ∧
    ((zeroRetSyms B S.module).contains r.symbol = true → G'.spent = 0) ∧ CellsKeep base s s' G G' ∧
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧ AtReturn fr' v ∧
    ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs'

/-- What a run of the blocks to the outcome `o` gives the spec from the frame `fr`. -/
def BlocksPost (G : W) (s : InterpState) (w : World) (fr : Frame) (o : FOut) : Prop :=
  (∀ vals hs', o = .ret vals hs' → RetPost B P S regionLen creations I r base rest G s w fr vals hs') ∧
  (∀ out, o = .halt out → QuietB rest → HaltsAs P (specHost regionLen creations) I ⟨fr :: rest⟩ s w out)

/-- What the run of one block that goes to the block `dest` gives: the spec's steps to a frame that stands there. -/
def GotoPost (id dest : Nat) (G : W) (s : InterpState) (w : World) (fr : Frame) (env' : HEnv)
    (hs' : Fe.Sonatina.H.State) : Prop :=
  ∃ G' s' w' fr', G ≤ G' ∧ CellsKeep base s s' G G' ∧
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧
    AtBlock B P S fns regionLen creations I r sh base rest env' (some id) dest G' s' w' fr' ∧ StRel G' s' w' hs'

end Defs

/-- What a run of an accepted function from its prologue, chain entry/continuation, `divChecked` middle block, or
    helper block gives the spec: the motive of `ExecBlocks`. -/
def BlocksMotive (B : Budgets) (P : Program) (S : HSection) (fns : List FnRec) (regionLen : Nat)
    (creations : List (String × ByteArray)) (I : ExecutionEnv) (f : HFunc) (env : HEnv) (prev : Option Nat) (id : Nat)
    (hs : Fe.Sonatina.H.State) (o : FOut) : Prop :=
  ∀ (r : FnRec) (sh : Shape) (base : Nat) (G : W) (s : InterpState) (w : World) (fr : Frame) (rest : List Frame),
    shapeOfB B P S.module fns r (zeroRetSyms B S.module) = some sh → f = sh.f → HeapRoom B r G →
    AtBlock B P S fns regionLen creations I r sh base rest env prev id G s w fr → StRel G s w hs →
    BlocksPost B P S regionLen creations I r base rest G s w fr o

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

/-! ## Inside a chain -/

/-- The run stands at the first instruction of the U block `bU` (its id `u`) of the chain `cs`, its phis entered: the
    stages `pre` are behind, `suf` ahead, the statements `sts` left to check from the state `a`, those of the block from
    its instruction `pos`.  `hd` is a division whose zero check was the last stage, and whose instruction is `bU`'s
    first. -/
structure ChainAt (B : Budgets) (P : Program) (S : HSection) (fns : List FnRec) (r : FnRec) (sh : Shape) (base : Nat)
    (G : W) (s : InterpState) (fr : Frame) (env : HEnv) (cs : ChainSh) (pre suf : List SplitStage)
    (hd : Option HeadDiv) (u : Nat) (bU : HBlock) (pos : Nat) (a : Abs) (sts : List Statement) : Prop where
  mem : cs ∈ sh.chains
  noAssert : cs.assertMsgAlloc? = none
  stages : pre ++ suf = cs.stages
  link : ChainLinked B S.module.structs P sh.f fns sh.body r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs
    cs.exit (zeroRetSyms B S.module) (if cs.termTag?.isSome then 1 else 0) suf u bU pos a sts
  block : fr.block = cs.n
  stmt : fr.stmt + (if hd.isSome then 1 else 0) = stageStmtCount pre
  head : match (generalizing := false) hd with
    | none => pos = 0 ∧ Inv G s base P sh.body r fr env a
    | some d => pos = 1 ∧ d.u = u ∧ d.postExit = a ∧ Inv G s base P sh.body r fr env d.preExit ∧
      d.Valid P sh.body r fr env ∧ AtStmt fr cs.blkN d.st ∧ bU.body[0]? = some d.inst

section Chain

variable {B : Budgets} {S : HSection} {r : FnRec} {sh : Shape} {base : Nat} {G G₁ : W} {s s₁ : InterpState}
  {w w₁ : World} {fr fr₁ : Frame} {rest : List Frame} {env env₂ : HEnv} {hs hs₂ : Fe.Sonatina.H.State} {cs : ChainSh}
  {pre suf : List SplitStage} {stg : SplitStage} {hd : Option HeadDiv} {id dest u : Nat} {blk bU : HBlock} {pos : Nat}
  {a : Abs} {sts : List Statement} {o : BOut}

/-! ### Composition: the steps of one block, then what follows -/

theorem RetPost.after {vals : List Fe.Sonatina.H.Val}
    (h : RetPost B P S regionLen creations I r base rest G₁ s₁ w₁ fr₁ vals hs₂) (hG : G ≤ G₁)
    (hk : CellsKeep base s s₁ G G₁)
    (hst : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr₁ :: rest⟩ s₁ w₁) :
    RetPost B P S regionLen creations I r base rest G s w fr vals hs₂ := by
  obtain ⟨v, G', s', w', fr', hG', hsp, hzr, hk', hst', hatr, hv, hrel⟩ := h
  exact ⟨v, G', s', w', fr', W.le_trans hG hG', hsp, hzr, hk.trans hk' hG.2.2.2.1, hst.trans hst', hatr, hv, hrel⟩

theorem BlocksPost.after {o : FOut} (h : BlocksPost B P S regionLen creations I r base rest G₁ s₁ w₁ fr₁ o)
    (hG : G ≤ G₁) (hk : CellsKeep base s s₁ G G₁)
    (hst : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr₁ :: rest⟩ s₁ w₁) :
    BlocksPost B P S regionLen creations I r base rest G s w fr o :=
  ⟨fun vals hs' ho => (h.1 vals hs' ho).after hG hk hst, fun out ho hq => (h.2 out ho hq).after hst⟩

theorem GotoPost.after (h : GotoPost B P S fns regionLen creations I r sh base rest id dest G₁ s₁ w₁ fr₁ env₂ hs₂)
    (hG : G ≤ G₁) (hk : CellsKeep base s s₁ G G₁)
    (hst : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr₁ :: rest⟩ s₁ w₁) :
    GotoPost B P S fns regionLen creations I r sh base rest id dest G s w fr env₂ hs₂ := by
  obtain ⟨G', s', w', fr', hG', hk', hst', hat, hrel⟩ := h
  exact ⟨G', s', w', fr', W.le_trans hG hG', hk.trans hk' hG.2.2.2.1, hst.trans hst', hat, hrel⟩

/-- The spec already stands at the next block. -/
theorem AtBlock.gotoPost (h : AtBlock B P S fns regionLen creations I r sh base rest env₂ (some id) dest G s w fr)
    (hrel : StRel G s w hs₂) : GotoPost B P S fns regionLen creations I r sh base rest id dest G s w fr env₂ hs₂ :=
  ⟨G, s, w, fr, W.le_refl G, CellsKeep.refl base s G, .refl _ _ _, h, hrel⟩

/-! ### The statements of one block of a chain -/

/-- The first block of a chain, its phis entered. -/
theorem ChainFacts.at_entry (CF : ChainFacts B S.module.structs P sh.f fns sh.body r cs (zeroRetSyms B S.module)) (hcs : cs ∈ sh.chains)
    (hnoA : cs.assertMsgAlloc? = none) (hblk : fr.block = cs.n) (hst : fr.stmt = 0)
    (hinv : Inv G s base P sh.body r fr env cs.base) :
    ChainAt B P S fns r sh base G s fr env cs [] cs.stages none cs.u cs.entryBU 0 cs.base
      (carried cs.blkN cs.exitBU.term) :=
  ⟨hcs, hnoA, rfl, CF.linked_of_none hnoA, hblk, hst, rfl, hinv⟩

theorem ChainAt.baseInv (h : ChainAt B P S fns r sh base G s fr env cs pre suf hd u bU pos a sts) :
    segsBaseInv B S.module.structs P fns sh.body r cs.blkN G s base fr env a (BodyHead.ofDiv hd) := by
  have hh := h.head
  cases hd with
  | none => exact hh.2
  | some d => exact ⟨hh.2.2.2.1, hh.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1⟩

/-- The block's instructions: the division `hd`'s, if any, then those from `pos` on. -/
theorem ChainAt.insts (h : ChainAt B P S fns r sh base G s fr env cs pre suf hd u bU pos a sts) :
    bU.body = bodyHeadInsts (BodyHead.ofDiv hd) (bU.body.drop pos) := by
  have hh := h.head
  cases hd with
  | none => rw [hh.1]; rfl
  | some d =>
    obtain ⟨rfl, _, _, _, _, _, h0⟩ := hh
    cases hb : bU.body with
    | nil => rw [hb] at h0; cases h0
    | cons i is => rw [hb] at h0; cases h0; rfl

/-- The statements left stand in the N block after those of the stages behind. -/
theorem ChainAt.segsLeft (CF : ChainFacts B S.module.structs P sh.f fns sh.body r cs (zeroRetSyms B S.module))
    (h : ChainAt B P S fns r sh base G s fr env cs pre suf hd u bU pos a sts) :
    ∀ j st, sts[j]? = some st →
      cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := by
  rw [segsAtStmt0_ofDiv, h.stmt]
  exact CF.sts_drop h.noAssert h.stages h.link

theorem ChainAt.count (h : ChainAt B P S fns r sh base G s fr env cs pre suf hd u bU pos a sts)
    (segs : List (Statement × List HStmt)) :
    fr.stmt + segsStepCount segs (BodyHead.ofDiv hd) = stageStmtCount pre + segs.length := by
  rw [segsStepCount_ofDiv, ← Nat.add_assoc, h.stmt]

private theorem chainTermOk_tag_facts {P : Program} {b : Body} {U : HModule} {r : FnRec} {blks : List ChainSh}
    {cs : ChainSh} {tv : Nat} {ty : Fe.Sonatina.Ty} {u : Nat}
    (htok : chainTermOk P b U r blks cs = true) (hnoA : cs.assertMsgAlloc? = none)
    (htg : cs.termTag? = some (tv, ty, u)) :
    ∃ op vs, tv ∉ cs.exit.dU ∧ cs.exit.cls op = some (.enum vs) ∧ r.val op = some (.var u) := by
  unfold chainTermOk at htok; simp only [hnoA, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, htg] at htok
  cases hN : cs.blkN.terminator <;> simp only [hN] at htok <;> try cases htok
  next op _ _ _ =>
  cases hU : cs.exitBU.term <;> simp only [hU] at htok <;> try cases htok
  next bt =>
  cases bt <;> try cases htok
  next sOp _ _ =>
  cases sOp <;> try cases htok
  cases hcls : cs.exit.cls op.value <;> simp only [hcls] at htok <;> try cases htok
  next cl =>
  cases cl <;> try cases htok
  next vs =>
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_iff_mem] at htok
  exact ⟨op.value, vs, by simpa [List.contains_iff_mem] using htok.1.1.1.1.1.2, hcls, valIs_eq htok.1.1.1.1.2⟩

/-- **The chain's last block**: its statements are the N block's last, up to the terminator (including any 1-instruction
    `enum.tag` terminator prefix). -/
theorem ChainAt.runTail (F : ShapeFacts B P S.module fns r sh (zeroRetSyms B S.module))
    (h : ChainAt B P S fns r sh base G s fr env cs pre [] hd u bU pos a sts)
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env bU.body hs o) (hrel : StRel G s w hs)
    (hbd : HeapRoom B r G) (hq : ∀ out, o = .halt out → QuietB rest) :
    u = cs.exitU ∧ bU = cs.exitBU ∧ ∃ n, fr.stmt + n = (carried cs.blkN cs.exitBU.term).length ∧
      match o with
      | .cont env₂ hs₂ =>
        ∃ G' s' w' fr', G ≤ G' ∧ CellsKeep base s s' G G' ∧
          Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧
          fr'.block = fr.block ∧ fr'.stmt = fr.stmt + n ∧ Inv G' s' base P sh.body r fr' env₂ cs.exit ∧
          StRel G' s' w' hs₂ ∧
          (∀ tv ty u, cs.termTag? = some (tv, ty, u) →
            ∀ tb tag hfs, env₂[u]? = some (.agg [.int tb tag, .agg hfs]) → env₂[tv]? = some (.int tb tag))
      | .halt out => HaltsAs P (specHost regionLen creations) I ⟨fr :: rest⟩ s w out := by
  have CF := F.chains cs h.mem
  obtain ⟨rfl, rfl, rfl, rfl, -, hts, htok⟩ := h.link
  have hlenEq : fr.stmt + segsStepCount cs.tailSegs (BodyHead.ofDiv hd) = (carried cs.blkN cs.exitBU.term).length := by
    rw [h.count, ← CF.stmtList_eq h.noAssert, ChainSh.stmtList, ← stageStmtCount_eq_stmtList_len, ← h.stages,
      List.append_nil]
  cases htg : cs.termTag? with
  | none =>
    simp only [htg, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hts
    obtain ⟨hmap, hflat⟩ := segsOf_spec hts
    have hbp := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) cs.tailSegs .none
      cs.tailBase cs.exit base G s w fr rest
      (by rw [tailInsts_ofDiv, tailInsts_nil_eq, List.append_nil, ← hflat]; exact h.insts)
      htok (by rw [hmap]; exact h.segsLeft CF) (fun _ hc => by cases hc) (fun _ _ _ _ _ hc => by cases hc)
      (fun _ hc => by cases hd <;> cases hc) (by rw [h.block]; exact CF.blkN) h.baseInv (segsRel_ofDiv hd hrel) hbd hq
    refine ⟨rfl, rfl, _, hlenEq, ?_⟩
    cases o with
    | cont env₂ hs₂ =>
      obtain ⟨G', s', w', fr', hG, hk, hst, hb', hn', hinv', hrel', -, -⟩ := hbp
      exact ⟨G', s', w', fr', hG, hk, hst, hb', hn', hinv', hrel', fun _ _ _ hc => by cases hc⟩
    | halt out => exact hbp
  | some p =>
    rcases p with ⟨tv, ty, u⟩
    simp only [htg, Option.isSome_some, ↓reduceIte] at hts
    obtain ⟨hposLen, hlast⟩ := CF.termTagOk tv ty u htg
    obtain ⟨op, vs, htv, hcls, hval⟩ := chainTermOk_tag_facts (F.terms cs h.mem) h.noAssert htg
    obtain ⟨hmap, hflat⟩ := segsOf_spec_tag hlast hposLen hts
    have hbp := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) cs.tailSegs (.enumTag tv ty u op vs)
      cs.tailBase cs.exit base G s w fr rest
      (by rw [tailInsts_ofDiv, tailInsts_nil_eq, ← hflat]; exact h.insts)
      htok (by rw [hmap]; exact h.segsLeft CF) (fun _ hc => by cases hc)
      (fun tv' ty' u' op' vs' hc => by cases hc; exact ⟨htv, hcls, hval⟩)
      (fun _ hc => by cases hd <;> cases hc) (by rw [h.block]; exact CF.blkN) h.baseInv (segsRel_ofDiv hd hrel) hbd hq
    refine ⟨rfl, rfl, _, hlenEq, ?_⟩
    cases o with
    | cont env₂ hs₂ =>
      obtain ⟨G', s', w', fr', hG, hk, hst, hb', hn', hinv', hrel', -, htagPost⟩ := hbp
      refine ⟨G', s', w', fr', hG, hk, hst, hb', hn', hinv', hrel', fun tv' ty' u' hc => ?_⟩
      cases hc
      exact htagPost tv ty u op vs rfl
    | halt out => exact hbp

/-- **A block that ends in a split**: its statements, then the split's, whose outcome `SplitTarget` gives. -/
theorem ChainAt.runStage (CF : ChainFacts B S.module.structs P sh.f fns sh.body r cs (zeroRetSyms B S.module))
    (h : ChainAt B P S fns r sh base G s fr env cs pre (stg :: suf) hd u bU pos a sts)
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env bU.body hs o) (hrel : StRel G s w hs)
    (hbd : HeapRoom B r G) (hq : ∀ out, o = .halt out → QuietB rest) :
    bU = stg.bU ∧ ∃ n, fr.stmt + n = stageStmtCount pre + stg.preSegs.length ∧
      BodyPost P (specHost regionLen creations) I base sh.body r cs.blkN (.split stg) rest G s w fr stg.preExit n o := by
  have hsts := h.segsLeft CF
  obtain ⟨rfl, rfl, rfl, rfl, -, hpreOk, hdrop, hspOk, remSts, bUNext, rfl, -⟩ := h.link
  refine ⟨rfl, _, h.count stg.preSegs, ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) stg.preSegs (.split stg) stg.base
    stg.preExit base G s w fr rest ?_ hpreOk (fun j st hj => hsts j st ?_) ?_ (fun _ _ _ _ _ hc => by cases hc)
    (fun _ h => by cases hd <;> cases h) (by rw [h.block]; exact CF.blkN) h.baseInv (segsRel_ofDiv hd hrel) hbd hq⟩
  · rw [tailInsts_ofDiv, tailInsts_nil_eq, ← hdrop]
    exact h.insts
  · rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
    exact hj
  · rintro stg' h_eq; cases h_eq
    refine ⟨hspOk, rfl, ?_⟩
    rw [h.count, ← h.stmt, ← segsAtStmt0_ofDiv]
    exact hsts _ _ (by simp)

/-! ### The terminators of a chain's blocks -/

/-- After the last block's statements the spec's frame is at the N block's terminator, when U's own terminator is no
    halt that stands for a statement. -/
theorem ChainAt.atTerm {n : Nat} (CF : ChainFacts B S.module.structs P sh.f fns sh.body r cs (zeroRetSyms B S.module)) (hblk : fr₁.block = cs.n)
    (hn : fr₁.stmt = n) (hlen : n = (carried cs.blkN cs.exitBU.term).length)
    (hinv : Inv G s base P sh.body r fr₁ env cs.exit)
    (ht : (∀ a b, cs.exitBU.term ≠ .revertWord a b) ∧ (∀ a l, cs.exitBU.term ≠ .base (.evmRevert a l)) ∧
      cs.exitBU.term ≠ .base .evmInvalid ∧ ∀ o, cs.exitBU.term ≠ .returnWord o) : AtTerm fr₁ cs.blkN := by
  rw [carried_eq ht.1 ht.2.1 ht.2.2.1 ht.2.2.2, Array.length_toList] at hlen
  exact ⟨hinv.body ▸ hinv.flags, by rw [hinv.body, hblk]; exact CF.blkN,
    Array.getElem?_eq_none (Nat.le_of_eq (hn.trans hlen).symm), hinv.work⟩

/-- **An edge**: U's jump or branch at the chain's end goes to the first block of the chain the spec goes to, its phis
    the N block's parameters (`chain_term_goto`). -/
theorem ChainAt.goto_exit (F : ShapeFacts B P S.module fns r sh (zeroRetSyms B S.module))
    (h : ChainAt B P S fns r sh base G s fr env cs pre [] hd u bU pos a sts)
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env bU.body hs (.cont env₂ hs₂))
    (ht : stepTerm I env₂ hs₂ bU.term = .goto dest) (hrel : StRel G s w hs) (hbd : HeapRoom B r G) :
    GotoPost B P S fns regionLen creations I r sh base rest u dest G s w fr env₂ hs₂ := by
  have CF := F.chains cs h.mem
  obtain ⟨rfl, rfl, n, hlen, G', s', w', fr', hG, hk, hst, hb', hn', hinv', hrel', htag⟩ :=
    h.runTail (rest := rest) F ihb hrel hbd nofun
  have hat := ChainAt.atTerm CF (hb'.trans h.block) hn' hlen hinv' (stepTerm_goto ht)
  obtain ⟨ct, hct, fr'', rfl, hblk, hst0, hstep, hinvT⟩ :=
    chain_term_goto (host := specHost regionLen creations) (rest := rest) (w := w') (F.terms cs h.mem) h.noAssert htag
      (fun ct hct => ⟨(F.chains ct hct).blkN, (F.chains ct hct).phisOk⟩) hat hinv' ht
  exact ⟨G', s', w', fr'', hG, hk, hst.trans (.single hstep), .entry hct rfl hblk hst0 (hinvT S.module.structs), hrel'⟩

/-- **The edge of a split**: to a helper block, where the spec's check fails, or on along the chain, the check's
    statement done (a checked operation, an index check) or still to do (a division, whose instruction is the next
    block's first, or stands in a middle block). -/
theorem ChainAt.goto_split (h : ChainAt B P S fns r sh base G₁ s₁ fr₁ env cs pre (stg :: suf) hd u stg.bU pos a sts)
    (hblk : fr.block = cs.n) (hst : fr.stmt = stageStmtCount pre + stg.preSegs.length)
    (hat : AtStmt fr cs.blkN stg.splitStmt) (hinv : Inv G s base P sh.body r fr env₂ stg.preExit)
    (htgt : SplitTarget P (specHost regionLen creations) I base sh.body r rest G s w fr env₂ stg dest)
    (hrel : StRel G s w hs₂) : GotoPost B P S fns regionLen creations I r sh base rest u dest G s w fr env₂ hs₂ := by
  have hlink := h.link
  obtain ⟨-, -, -, -, hfb, hpreOk, hdrop, hspOk, remSts, bUNext, -, hbUNext, hphis, hnh, hmid, hlink'⟩ := h.link
  have hstages : (pre ++ [stg]) ++ suf = cs.stages := by simpa using h.stages
  have hcount : stageStmtCount (pre ++ [stg]) = fr.stmt + 1 := by rw [stageStmtCount_snoc, hst, Nat.add_assoc]
  rcases htgt with ⟨hk, hlook, hx⟩ | hm
  · exact AtBlock.gotoPost (.helper hlook hx) hrel
  · cases hkS : stg.kind with
    | checkedArith | checkIndex =>
      simp only [hkS] at hm
      obtain ⟨rfl, fr', hst', hb', hn', hinv'⟩ := hm
      have hnp : stg.nextPos = 0 := by simpa [SplitStage.nextHeadInst?, hkS] using hnh
      exact ⟨G, s, w, fr', W.le_refl G, CellsKeep.refl base s G, hst',
        .cont h.mem ⟨h.noAssert, pre ++ [stg], suf, none, _, bUNext, _, _, remSts, hstages, hlink', rfl, hb'.trans hblk,
          hphis, hn'.trans hcount.symm, hnp, hinv'⟩, hrel⟩
    | divRem =>
      simp only [hkS] at hm
      obtain ⟨d, rfl, hu, hst_eq, hpe, hpo, hinst, -, hval⟩ := hm
      simp only [hinst] at hnh
      exact AtBlock.gotoPost (.cont h.mem ⟨h.noAssert, pre ++ [stg], suf, some d, _, bUNext, _, _, remSts, hstages,
        hlink', rfl, hblk, hphis, hcount.symm, hnh.2, hu, hpo, hpe ▸ hinv, hval, hst_eq ▸ hat, hnh.1⟩) hrel
    | divChecked =>
      simp only [hkS] at hm
      obtain ⟨dm, rfl, hmu, hbm, hnu, hst_eq, hpe, hpo, -, hval⟩ := hm
      have hbMid : sh.f.block? dm.midU = some dm.bMid := by simpa [hkS, hmu, hbm] using hmid
      have hnp : stg.nextPos = 0 := by simpa [SplitStage.nextHeadInst?, hkS] using hnh
      exact AtBlock.gotoPost (.divMid h.mem ⟨pre, stg, suf, dm, remSts, bUNext, h.stages,
        ⟨rfl, rfl, rfl, rfl, hfb, hpreOk, hdrop, hspOk, remSts, bUNext, rfl, hbUNext, hphis, hnh, hmid, hlink'⟩, rfl,
        hbMid, hnu, hst_eq, hpe, hpo, hnp, hphis, hbUNext, hblk, hst, hst_eq ▸ hat, hpe ▸ hinv, hval⟩) hrel

/-- A block of a chain that goes on. -/
theorem ChainAt.goto (F : ShapeFacts B P S.module fns r sh (zeroRetSyms B S.module))
    (h : ChainAt B P S fns r sh base G s fr env cs pre suf hd u bU pos a sts)
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env bU.body hs (.cont env₂ hs₂))
    (ht : stepTerm I env₂ hs₂ bU.term = .goto dest) (hrel : StRel G s w hs) (hbd : HeapRoom B r G) :
    GotoPost B P S fns regionLen creations I r sh base rest u dest G s w fr env₂ hs₂ := by
  cases suf with
  | nil => exact h.goto_exit F ihb ht hrel hbd
  | cons stg suf =>
    obtain ⟨rfl, n, hn, G', s', w', fr', hG, hk, hst, hb', hn', hinv', hrel', htgt, -⟩ :=
      h.runStage (rest := rest) (F.chains cs h.mem) ihb hrel hbd nofun
    obtain ⟨hat, hgt, -, -⟩ := htgt stg rfl
    exact (h.goto_split (hb'.trans h.block) (hn'.trans hn) hat hinv' (hgt dest ht) hrel').after hG hk hst

/-- **A return**: only the chain's last block returns (`term_sound`). -/
theorem ChainAt.ret {vals : List Fe.Sonatina.H.Val} (F : ShapeFacts B P S.module fns r sh (zeroRetSyms B S.module))
    (h : ChainAt B P S fns r sh base G s fr env cs pre suf hd u bU pos a sts)
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env bU.body hs (.cont env₂ hs₂))
    (ht : stepTerm I env₂ hs₂ bU.term = .ret vals) (hrel : StRel G s w hs) (hbd : HeapRoom B r G) :
    RetPost B P S regionLen creations I r base rest G s w fr vals hs₂ := by
  have CF := F.chains cs h.mem
  cases suf with
  | nil =>
    obtain ⟨rfl, rfl, n, hlen, G', s', w', fr', hG, hk, hst, hb', hn', hinv', hrel', -⟩ :=
      h.runTail (rest := rest) F ihb hrel hbd nofun
    obtain ⟨ops, hU⟩ := stepTerm_ret ht
    have hat := ChainAt.atTerm CF (hb'.trans h.block) hn' hlen hinv' (by rw [hU]; exact ⟨nofun, nofun, nofun, nofun⟩)
    obtain ⟨v, hret, hv⟩ := term_sound (chain_term_ret (F.terms cs h.mem) h.noAssert ht) hinv'
      (by rw [hb', h.block]; exact CF.blkN) hat.stmt ht
    exact ⟨v, G', s', w', fr', hG, Nat.le_trans hinv'.spent (F.spentLe cs h.mem),
      fun hz => Nat.eq_zero_of_le_zero (Nat.le_trans hinv'.spent (Nat.le_of_eq (F.zeroRetOk hz cs h.mem (by simp [isRetTerm, hU])))),
      hk, hst, hret, hv, hrel'⟩
  | cons stg suf =>
    obtain ⟨rfl, n, hn, G', s', w', fr', _, _, _, _, _, _, _, htgt, -⟩ := h.runStage (rest := rest) CF ihb hrel hbd nofun
    exact absurd ht ((htgt stg rfl).2.2.1 vals)

/-- **A terminator that halts**: only the chain's last block's does (`chain_term_haltB`). -/
theorem ChainAt.halt {out : Fe.Sonatina.H.Outcome} (F : ShapeFacts B P S.module fns r sh (zeroRetSyms B S.module))
    (h : ChainAt B P S fns r sh base G s fr env cs pre suf hd u bU pos a sts)
    (hbody : ExecBody S I env bU.body hs (.cont env₂ hs₂))
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env bU.body hs (.cont env₂ hs₂))
    (ht : stepTerm I env₂ hs₂ bU.term = .halt out) (hrel : StRel G s w hs) (hbd : HeapRoom B r G) (hq : QuietB rest) :
    HaltsAs P (specHost regionLen creations) I ⟨fr :: rest⟩ s w out := by
  have CF := F.chains cs h.mem
  cases suf with
  | nil =>
    obtain ⟨rfl, rfl, n, hlen, G', s', w', fr', hG, hk, hst, hb', hn', hinv', hrel', htag⟩ :=
      h.runTail (rest := rest) F ihb hrel hbd nofun
    exact HaltsAs.after (chain_term_haltB (F.terms cs h.mem) h.noAssert htag hbody ht hinv'
      (by rw [hb', h.block]; exact CF.blkN) (hn'.trans hlen) hq hrel') hst
  | cons stg suf =>
    obtain ⟨rfl, n, hn, G', s', w', fr', _, _, _, _, _, _, _, htgt, -⟩ := h.runStage (rest := rest) CF ihb hrel hbd nofun
    exact absurd ht ((htgt stg rfl).2.2.2 out)

/-- **A halt among the statements** of a chain's block. -/
theorem ChainAt.bodyHalt {out : Fe.Sonatina.H.Outcome} (F : ShapeFacts B P S.module fns r sh (zeroRetSyms B S.module))
    (h : ChainAt B P S fns r sh base G s fr env cs pre suf hd u bU pos a sts)
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env bU.body hs (.halt out)) (hrel : StRel G s w hs)
    (hbd : HeapRoom B r G) (hq : QuietB rest) :
    HaltsAs P (specHost regionLen creations) I ⟨fr :: rest⟩ s w out := by
  have CF := F.chains cs h.mem
  cases suf with
  | nil => obtain ⟨-, -, n, -, hsim⟩ := h.runTail F ihb hrel hbd (fun _ _ => hq); exact hsim
  | cons stg suf => obtain ⟨-, n, -, hpost⟩ := h.runStage CF ihb hrel hbd (fun _ _ => hq); exact hpost

/-! ### The other blocks -/

/-- **The prologue** allocates dead objects and jumps to the entry block's chain. -/
theorem shapePrologue_run (F : ShapeFacts B P S.module fns r sh (zeroRetSyms B S.module)) (hblk : fr.block = sh.body.entry) (hst : fr.stmt = 0)
    (hinv : Inv G s base P sh.body r fr env (entryAbsB (!B.isEmpty) P sh.body r sh.f.params)) (hrel : StRel G s w hs)
    (hbody : ExecBody S I env sh.pro.body hs o) :
    ∃ env₂ hs₂ dest, o = .cont env₂ hs₂ ∧ stepTerm I env₂ hs₂ sh.pro.term = .goto dest ∧
      GotoPost B P S fns regionLen creations I r sh base rest id dest G s w fr env₂ hs₂ := by
  obtain ⟨env₂, hs₂, rfl, hag, hw, hh, hsz, hbl⟩ := deadObjsIn_run F.proBody hbody
  obtain ⟨b0, hb0, hn0, hterm, hb0p, -, hle⟩ := F.b0
  refine ⟨env₂, hs₂, b0.u, rfl, by rw [hterm]; rfl, AtBlock.gotoPost (.entry hb0 rfl (hblk.trans hn0.symm) hst ?_)
    (hrel.keepBlocks hw hh hsz hbl)⟩
  intro env₁ he
  rw [enter_noPhis hb0p] at he
  cases he
  exact (hinv.bindDead fun k hk => hag k (deadObjsIn_params F.proBody k hk)).weaken hle

/-- **The middle block of a checked division** goes to its panic block or on along the chain (`divMid_step`). -/
theorem DivMidAt.run (F : ShapeFacts B P S.module fns r sh (zeroRetSyms B S.module)) (hcs : cs ∈ sh.chains)
    (h : DivMidAt B S.module.structs (zeroRetSyms B S.module) P sh.f fns sh.body r G s base fr env id cs) (hb : sh.f.block? id = some blk)
    (hrel : StRel G s w hs) (hbody : ExecBody S I env blk.body hs o) :
    ∃ env₂ hs₂, o = .cont env₂ hs₂ ∧
      (∀ dest, stepTerm I env₂ hs₂ blk.term = .goto dest →
        GotoPost B P S fns regionLen creations I r sh base rest id dest G s w fr env₂ hs₂) ∧
      (∀ vals, stepTerm I env₂ hs₂ blk.term ≠ .ret vals) ∧ ∀ out, stepTerm I env₂ hs₂ blk.term ≠ .halt out := by
  obtain ⟨pre, stg, suf, dm, remSts, bUNext, hpp, hlink, rfl, hbMid, hnu, hst_eq, hpe, hpo, hnp, hphis, hbUNext, hblk,
    hst, hat, hinv, hval⟩ := h
  rw [hbMid] at hb; cases hb
  obtain ⟨hno, hcont⟩ := divMid_step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel hbody
  cases o with
  | halt out => exact (hno out rfl).elim
  | cont env₂ hs₂ =>
    obtain ⟨hrel₂, hgt, hnr, hnh⟩ := hcont env₂ hs₂ rfl
    refine ⟨env₂, hs₂, rfl, fun dest ht => ?_, hnr, hnh⟩
    rcases hgt dest ht with ⟨rfl, hx⟩ | ⟨rfl, fr', hst', hb', hn', hinv'⟩
    · exact AtBlock.gotoPost (.helper (divMid_panic hval) hx) hrel₂
    · obtain ⟨-, -, -, -, -, -, -, -, remSts', bUNext', -, hbUNext', -, -, -, hlink'⟩ := hlink
      rw [hbUNext] at hbUNext'; cases hbUNext'
      exact ⟨G, s, w, fr', W.le_refl G, CellsKeep.refl base s G, hst',
        .cont hcs ⟨(F.chains cs hcs).noAssert_of_mem (stg := stg) (by rw [← hpp]; simp), pre ++ [stg], suf, none, _,
          bUNext, _, _, remSts', by simpa using hpp, hlink', hnu, hb'.trans hblk, hphis,
          by simp [hn', hst, stageStmtCount_snoc, Nat.add_assoc], hnp, hpo ▸ hinv'⟩, hrel₂⟩

/-! ## The run of one block -/

/-- The run has entered the U block `blk`, its phis bound: what `AtBlock` becomes when `blk` is looked up and entered.
    The block of an `assert!`'s message, which is a chain of its own (`mkChain`), is told apart here. -/
inductive Entered (B : Budgets) (P : Program) (S : HSection) (fns : List FnRec) (regionLen : Nat)
    (creations : List (String × ByteArray)) (I : ExecutionEnv) (r : FnRec) (sh : Shape) (base : Nat) (rest : List Frame)
    (id : Nat) (blk : HBlock) (env : HEnv) (G : W) (s : InterpState) (w : World) (fr : Frame) : Prop
  | prologue (hpro : blk = sh.pro) (hblk : fr.block = sh.body.entry) (hst : fr.stmt = 0)
      (hinv : Inv G s base P sh.body r fr env (entryAbsB (!B.isEmpty) P sh.body r sh.f.params))
  | chain {cs : ChainSh} {pre suf : List SplitStage} {hd : Option HeadDiv} {pos : Nat} {a : Abs} {sts : List Statement}
      (h : ChainAt B P S fns r sh base G s fr env cs pre suf hd id blk pos a sts)
  | assertMsg {blkN : Block} {a : Abs} {allocLen : Nat} {msg : String} (hok : assertMsgBlockOk msg blk = some allocLen)
      (hbud : a.spent + Fe.Sonatina.H.align32 allocLen ≤ budgetOf B r.symbol) (hstmts : blkN.statements = #[])
      (hterm : blkN.terminator = .fail (.assert (some msg))) (hblk : sh.body.blocks[fr.block]? = some blkN)
      (hst : fr.stmt = 0) (hinv : Inv G s base P sh.body r fr env a)
  | divMid {cs : ChainSh} (hcs : cs ∈ sh.chains)
      (h : DivMidAt B S.module.structs (zeroRetSyms B S.module) P sh.f fns sh.body r G s base fr env id cs) (hb : sh.f.block? id = some blk)
  | helper {hk : Helper} (hbody : blk.body = []) (hterm : helperTermOk hk blk.term = true)
      (hx : HelperExit P (specHost regionLen creations) I ⟨fr :: rest⟩ s w hk)

theorem AtBlock.enter {prev : Option Nat} {env₁ : HEnv} (F : ShapeFacts B P S.module fns r sh (zeroRetSyms B S.module))
    (h : AtBlock B P S fns regionLen creations I r sh base rest env prev id G s w fr) (hb : sh.f.block? id = some blk)
    (he : Fe.Sonatina.H.enter S.module.structs env prev blk = some env₁) :
    Entered B P S fns regionLen creations I r sh base rest id blk env₁ G s w fr := by
  cases h with
  | prologue hid hblk hst hinv =>
    subst hid
    rw [block?_head F.pro] at hb; cases hb
    rw [enter_noPhis F.proPhis] at he; cases he
    exact .prologue rfl hblk hst hinv
  | @entry cs hcs hid hblk hst hinv =>
    subst hid
    have CF := F.chains cs hcs
    rw [CF.entryBU] at hb; cases hb
    have hinv₁ := hinv env₁ he
    rcases CF.assertOrLinked with ⟨allocLen, msg, -, -, -, -, -, hstmts, hterm, hok, hexit⟩ | ⟨hnoA, -⟩
    · have hsp := F.spentLe cs hcs
      rw [hexit] at hsp
      exact .assertMsg hok hsp hstmts hterm (by rw [hblk]; exact CF.blkN) hst hinv₁
    · exact .chain (CF.at_entry hcs hnoA hblk hst hinv₁)
  | cont hcs h =>
    obtain ⟨hnoA, pre, suf, hd, u, bU, pos, a, sts, hpp, hlink, rfl, hblk, hphis, hst, hhd⟩ := h
    rw [hlink.block?] at hb; cases hb
    rw [enter_noPhis hphis] at he; cases he
    exact .chain ⟨hcs, hnoA, hpp, hlink, hblk, hst, hhd⟩
  | divMid hcs h =>
    have h' := h
    obtain ⟨_, _, _, dm, _, _, _, _, rfl, hbMid, _, _, _, _, _, _, _, _, _, _, _, hval⟩ := h'
    rw [hbMid] at hb; cases hb
    rw [enter_noPhis (divMid_phis hval)] at he; cases he
    exact .divMid hcs h hbMid
  | helper hlook hx =>
    obtain ⟨bH, hbH, hphis, hbody, hterm⟩ := helpersOk_lookup F.helpers hlook
    rw [hbH] at hb; cases hb
    rw [enter_noPhis hphis] at he; cases he
    exact .helper hbody hterm hx

/-- The budget left covers the allocation of an `assert!`'s message. -/
theorem assertMsg_room {sh : Shape} {a : Abs} {allocLen : Nat} {msg : String}
    (hok : assertMsgBlockOk msg blk = some allocLen)
    (hbud : a.spent + Fe.Sonatina.H.align32 allocLen ≤ budgetOf B r.symbol)
    (hinv : Inv G s base P sh.body r fr env a) (hrel : StRel G s w hs) (hbd : HeapRoom B r G) :
    hs.heapReq + Fe.Sonatina.H.align32 allocLen < Fe.Sonatina.H.heapBudget := by
  have hpos := assertMsgBlockOk_pos hok
  have hlt := hbd (by omega)
  have hreq := hrel.req
  have hsp := hinv.spent
  omega

/-- The block goes to another: the spec's steps to a frame that stands there. -/
theorem Entered.goto (F : ShapeFacts B P S.module fns r sh (zeroRetSyms B S.module))
    (h : Entered B P S fns regionLen creations I r sh base rest id blk env G s w fr)
    (hbody : ExecBody S I env blk.body hs (.cont env₂ hs₂)) (ht : stepTerm I env₂ hs₂ blk.term = .goto dest)
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env blk.body hs (.cont env₂ hs₂))
    (hrel : StRel G s w hs) (hbd : HeapRoom B r G) :
    GotoPost B P S fns regionLen creations I r sh base rest id dest G s w fr env₂ hs₂ := by
  cases h with
  | prologue hpro hblk hst hinv =>
    subst hpro
    obtain ⟨_, _, _, heq, ht', hpost⟩ := shapePrologue_run (regionLen := regionLen) (creations := creations) (rest := rest)
      (id := id) F hblk hst hinv hrel hbody
    cases heq
    rw [ht'] at ht; cases ht
    exact hpost
  | chain h => exact h.goto F ihb ht hrel hbd
  | assertMsg hok hbud hstmts hterm hblk hst hinv =>
    obtain ⟨_, _, _, heq, ht', -⟩ := assertMsg_run (host := specHost regionLen creations) (rest := rest) (w := w) hok
      (assertMsg_room hok hbud hinv hrel hbd) hstmts hterm hblk hst hinv hbody
    cases heq
    rw [ht'] at ht; cases ht
  | divMid hcs h hb =>
    obtain ⟨_, _, heq, hgt, -, -⟩ := h.run (regionLen := regionLen) (creations := creations) (rest := rest) F hcs hb
      hrel hbody
    cases heq
    exact hgt dest ht
  | helper _ hterm _ => exact absurd ht ((helperTerm_noGoto hterm).1 dest)

/-- The block returns. -/
theorem Entered.ret {vals : List Fe.Sonatina.H.Val} (F : ShapeFacts B P S.module fns r sh (zeroRetSyms B S.module))
    (h : Entered B P S fns regionLen creations I r sh base rest id blk env G s w fr)
    (hbody : ExecBody S I env blk.body hs (.cont env₂ hs₂)) (ht : stepTerm I env₂ hs₂ blk.term = .ret vals)
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env blk.body hs (.cont env₂ hs₂))
    (hrel : StRel G s w hs) (hbd : HeapRoom B r G) :
    RetPost B P S regionLen creations I r base rest G s w fr vals hs₂ := by
  cases h with
  | prologue hpro hblk hst hinv =>
    subst hpro
    obtain ⟨_, _, _, heq, ht', -⟩ := shapePrologue_run (regionLen := regionLen) (creations := creations) (rest := rest)
      (id := id) F hblk hst hinv hrel hbody
    cases heq
    rw [ht'] at ht; cases ht
  | chain h => exact h.ret F ihb ht hrel hbd
  | assertMsg hok hbud hstmts hterm hblk hst hinv =>
    obtain ⟨_, _, _, heq, ht', -⟩ := assertMsg_run (host := specHost regionLen creations) (rest := rest) (w := w) hok
      (assertMsg_room hok hbud hinv hrel hbd) hstmts hterm hblk hst hinv hbody
    cases heq
    rw [ht'] at ht; cases ht
  | divMid hcs h hb =>
    obtain ⟨_, _, heq, -, hnr, -⟩ := h.run (regionLen := regionLen) (creations := creations) (rest := rest) F hcs hb
      hrel hbody
    cases heq
    exact absurd ht (hnr vals)
  | helper _ hterm _ => exact absurd ht ((helperTerm_noGoto hterm).2 vals)

/-- The block's terminator halts. -/
theorem Entered.halt {out : Fe.Sonatina.H.Outcome} (F : ShapeFacts B P S.module fns r sh (zeroRetSyms B S.module))
    (h : Entered B P S fns regionLen creations I r sh base rest id blk env G s w fr)
    (hbody : ExecBody S I env blk.body hs (.cont env₂ hs₂)) (ht : stepTerm I env₂ hs₂ blk.term = .halt out)
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env blk.body hs (.cont env₂ hs₂))
    (hrel : StRel G s w hs) (hbd : HeapRoom B r G) (hq : QuietB rest) :
    HaltsAs P (specHost regionLen creations) I ⟨fr :: rest⟩ s w out := by
  cases h with
  | prologue hpro hblk hst hinv =>
    subst hpro
    obtain ⟨_, _, _, heq, ht', -⟩ := shapePrologue_run (regionLen := regionLen) (creations := creations) (rest := rest)
      (id := id) F hblk hst hinv hrel hbody
    cases heq
    rw [ht'] at ht; cases ht
  | chain h => exact h.halt F hbody ihb ht hrel hbd hq
  | assertMsg hok hbud hstmts hterm hblk hst hinv =>
    obtain ⟨_, _, _, heq, ht', hx⟩ := assertMsg_run (host := specHost regionLen creations) (rest := rest) (w := w) hok
      (assertMsg_room hok hbud hinv hrel hbd) hstmts hterm hblk hst hinv hbody
    cases heq
    rw [ht'] at ht; cases ht
    exact hx
  | divMid hcs h hb =>
    obtain ⟨_, _, heq, -, -, hnh⟩ := h.run (regionLen := regionLen) (creations := creations) (rest := rest) F hcs hb
      hrel hbody
    cases heq
    exact absurd ht (hnh out)
  | @helper hk _ hterm hx =>
    obtain ⟨out', ho, hm⟩ := helper_stepTerm (I := I) (env := env₂) (hs := hs₂) hterm
    rw [ho] at ht; cases ht
    exact ⟨hk.specExit, ⟨_, s, w, .refl _ _ _, hx⟩, hm⟩

/-- A statement of the block halts. -/
theorem Entered.bodyHalt {out : Fe.Sonatina.H.Outcome} (F : ShapeFacts B P S.module fns r sh (zeroRetSyms B S.module))
    (h : Entered B P S fns regionLen creations I r sh base rest id blk env G s w fr)
    (hbody : ExecBody S I env blk.body hs (.halt out))
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env blk.body hs (.halt out))
    (hrel : StRel G s w hs) (hbd : HeapRoom B r G) (hq : QuietB rest) :
    HaltsAs P (specHost regionLen creations) I ⟨fr :: rest⟩ s w out := by
  cases h with
  | prologue hpro hblk hst hinv =>
    subst hpro
    obtain ⟨_, _, heq, -⟩ := deadObjsIn_run F.proBody hbody
    cases heq
  | chain h => exact h.bodyHalt F ihb hrel hbd hq
  | assertMsg hok hbud hstmts hterm hblk hst hinv =>
    obtain ⟨_, _, _, heq, -⟩ := assertMsg_run (host := specHost regionLen creations) (rest := rest) (w := w) hok
      (assertMsg_room hok hbud hinv hrel hbd) hstmts hterm hblk hst hinv hbody
    cases heq
  | divMid hcs h hb =>
    obtain ⟨_, _, heq, -⟩ := h.run (regionLen := regionLen) (creations := creations) (rest := rest) F hcs hb hrel hbody
    cases heq
  | helper hnil _ _ => rw [hnil] at hbody; cases hbody

end Chain

/-! ## The run of the blocks

One theorem for each way `ExecBlocks` goes on after a block: to another block, a return, a halt of the terminator, a
halt among the statements. -/

section Blocks

variable {B : Budgets} {S : HSection} {f : HFunc} {env env₁ env₂ : HEnv} {prev : Option Nat} {id dest : Nat}
  {hs hs₂ : Fe.Sonatina.H.State} {blk : HBlock} {vals : List Fe.Sonatina.H.Val} {out : Fe.Sonatina.H.Outcome} {o : FOut}

theorem BlocksMotive.goto (hb : f.block? id = some blk)
    (he : Fe.Sonatina.H.enter S.module.structs env prev blk = some env₁)
    (hbody : ExecBody S I env₁ blk.body hs (.cont env₂ hs₂)) (ht : stepTerm I env₂ hs₂ blk.term = .goto dest)
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env₁ blk.body hs (.cont env₂ hs₂))
    (ihr : BlocksMotive B P S fns regionLen creations I f env₂ (some id) dest hs₂ o) :
    BlocksMotive B P S fns regionLen creations I f env prev id hs o := by
  intro r sh base G s w fr rest hsh hf hbd hat hrel
  subst hf
  have F := shapeFacts hsh
  obtain ⟨G', s', w', fr', hG, hk, hst, hat', hrel'⟩ := (hat.enter F hb he).goto F hbody ht ihb hrel hbd
  exact (ihr r sh base G' s' w' fr' rest hsh rfl (hbd.mono hG) hat' hrel').after hG hk hst

theorem BlocksMotive.ret (hb : f.block? id = some blk)
    (he : Fe.Sonatina.H.enter S.module.structs env prev blk = some env₁)
    (hbody : ExecBody S I env₁ blk.body hs (.cont env₂ hs₂)) (ht : stepTerm I env₂ hs₂ blk.term = .ret vals)
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env₁ blk.body hs (.cont env₂ hs₂)) :
    BlocksMotive B P S fns regionLen creations I f env prev id hs (.ret vals hs₂) := by
  intro r sh base G s w fr rest hsh hf hbd hat hrel
  subst hf
  have F := shapeFacts hsh
  exact ⟨fun _ _ heq => by cases heq; exact (hat.enter F hb he).ret F hbody ht ihb hrel hbd, nofun⟩

theorem BlocksMotive.halt (hb : f.block? id = some blk)
    (he : Fe.Sonatina.H.enter S.module.structs env prev blk = some env₁)
    (hbody : ExecBody S I env₁ blk.body hs (.cont env₂ hs₂)) (ht : stepTerm I env₂ hs₂ blk.term = .halt out)
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env₁ blk.body hs (.cont env₂ hs₂)) :
    BlocksMotive B P S fns regionLen creations I f env prev id hs (.halt out) := by
  intro r sh base G s w fr rest hsh hf hbd hat hrel
  subst hf
  have F := shapeFacts hsh
  exact ⟨nofun, fun _ heq hq => by cases heq; exact (hat.enter F hb he).halt F hbody ht ihb hrel hbd hq⟩

theorem BlocksMotive.bodyHalt (hb : f.block? id = some blk)
    (he : Fe.Sonatina.H.enter S.module.structs env prev blk = some env₁)
    (hbody : ExecBody S I env₁ blk.body hs (.halt out))
    (ihb : BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env₁ blk.body hs (.halt out)) :
    BlocksMotive B P S fns regionLen creations I f env prev id hs (.halt out) := by
  intro r sh base G s w fr rest hsh hf hbd hat hrel
  subst hf
  have F := shapeFacts hsh
  exact ⟨nofun, fun _ heq hq => by cases heq; exact (hat.enter F hb he).bodyHalt F hbody ihb hrel hbd hq⟩

end Blocks

end Fe.Link2
