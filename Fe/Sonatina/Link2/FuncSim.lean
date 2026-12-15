import Fe.Sonatina.Link2.BodySim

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

variable {P : Program} {fns : List FnRec} {regionLen : Nat} {creations : List (String × ByteArray)}
  {I : ExecutionEnv}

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
  case nil => intros; exact .nil
  case step => intro _ _ _ _ _ _ _ _ hi hbv _ ih; exact .inst (.step hi hbv) ih
  case exit => intro _ _ _ _ _ hi; exact .instHalt (.exit hi)
  case ub => intro _ _ _ _ hi; exact .instHalt (.ub hi)
  case alloca => intro _ _ _ _ _ _ _ _ _ _ hsi hn ha hf hbv _ ih; exact .inst (.alloca hsi hn ha hf hbv) ih
  case objAlloc => intro _ _ _ _ _ _ _ _ _ _ hsi hn ha hf hbv _ ih; exact .inst (.objAlloc hsi hn ha hf hbv) ih
  case malloc =>
    intro _ _ _ _ _ _ _ _ _ _ hsi hv hsc hbud ha hf hbv _ ih
    exact .inst (.malloc hsi hv hsc hbud ha hf hbv) ih
  case exhausted => intro _ _ _ _ _ _ hsi hv hsc hbud; exact .instHalt (.exhausted hsi hv hsc hbud)
  case call => intro _ _ _ _ _ _ _ _ _ _ _ hsi ha hcall hbv _ ihc ih; exact .call hall hsi ha hcall hbv ihc ih
  case callHalt => intro _ _ _ _ _ _ _ _ hsi ha hcall ihc; exact .callHalt hall hsi ha hcall ihc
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
  case mk => intro _ _ _ _ _ _ _ hf he hp hr ihr; exact .mk hf he hp hr ihr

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
