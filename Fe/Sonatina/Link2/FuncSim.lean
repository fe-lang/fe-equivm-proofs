import Fe.Sonatina.Link2.ChainSim
import Fe.Sonatina.Link2.HeapFunc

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

/-! ## The function -/

/-- **A function read statement by statement**: `enter` makes the frame, the run of the blocks from the prologue
    (`BlocksMotive`) does the rest, and the caller's ghost world takes in what the callee's holds (`W.afterCall`). -/
theorem shapeFunc_sound {B : Budgets} {P : Program} {S : HSection} {fns : List FnRec} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {r : FnRec} {sh : Shape} {fid : FuncId} {f : HFunc}
    {e : HBlock} {env : HEnv} {vs : List Fe.Sonatina.H.Val} {hs : Fe.Sonatina.H.State} {o : FOut} {G : W}
    {s : InterpState} {w : World} {args : Array Value} {effects : Array (Nat × Ref)} {rest : List Frame}
    (hsh : shapeOfB B P S.module fns r (zeroRetSyms B S.module) = some sh) (hfid : r.func? = some fid)
    (hf : S.module.func? r.symbol = some f) (he : f.blocks.head? = some e)
    (hp : bindVals S.module.structs {} f.params vs = some env)
    (ihr : BlocksMotive B P S fns regionLen creations I f env none e.id hs o)
    (hbd : budgetOf B r.symbol > 0 → G.req0 + G.spent + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget)
    (ha : ArgsRelB G s r args effects vs) (hec : !B.isEmpty = true → ErasedCapsRel P r args) (hrel : StRel G s w hs) :
    FuncPostZ (zeroRetSyms B S.module) B P regionLen creations I r fid args effects rest G s w o := by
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
  obtain ⟨hret, hhalt⟩ := ihr r sh s.cells.size G₀ s₀ w₀ fr₀ rest hsh rfl hbd₀ (.prologue rfl hblk hst0 hinv) hrel₀
  refine ⟨fun vals hs' heq => ?_, fun out heq hq => ?_⟩
  · obtain ⟨v, G_out, s', w', fr', hG, hsp_out, hzr_out, hk', hsteps, hatr, hv, hrel'⟩ := hret vals hs' heq
    have hGall : G.forCall G.frozen hs.heapReq ≤ G_out := W.le_trans hG₀ hG
    refine ⟨G.afterCall G_out, v, s', w',
          ⟨hGall.1, hGall.2.1, hGall.2.2.1, rfl, rfl, Nat.le_add_right _ _, hGall.2.2.2.2.2.2⟩,
          by simp [W.afterCall]; exact hsp_out,
          fun hz => by simp [W.afterCall, hzr_out hz],
          hk₀.trans hk' hG₀.2.2.2.1,
          ⟨fr₀, s₀, w₀, fr', hent, hsteps, hatr⟩,
          ValRel.worldFields (G := G_out) (G' := G.afterCall G_out) rfl rfl hGall.2.2.2.1.symm rfl rfl _ hv,
          hrel.afterCall hrel' hGall.2.2.2.2.1 hGall.2.2.2.1⟩
  · obtain ⟨e, ⟨m, s', w', hsteps, hx⟩, hm⟩ := hhalt out heq hq
    exact ⟨e, .inr ⟨fr₀, s₀, w₀, m, s', w', hent, hsteps, hx⟩, hm⟩

/-- A run of a function `checkFnB` accepts, by the run of its blocks: read statement by statement
    (`shapeFunc_sound`), recognized whole (`libFunc_sound`), delegating (`solSlotWrite_sound`), or walked by the heap
    tier (`heapFunc_sound`). -/
theorem FuncMotive.mk {B : Budgets} {P : Program} {S : HSection} {fns : List FnRec} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {g : String} {f : HFunc} {e : HBlock} {env : HEnv}
    {vs : List Fe.Sonatina.H.Val} {hs : Fe.Sonatina.H.State} {o : FOut}
    (hall : checkFnsB B P S.module fns = true)
    (hf : S.module.func? g = some f) (he : f.blocks.head? = some e)
    (hp : bindVals S.module.structs {} f.params vs = some env) (hr : ExecBlocks S I f env none e.id hs o)
    (ihr : BlocksMotive B P S fns regionLen creations I f env none e.id hs o)
    (hrm : ExecBlocksM S I (FuncMotive B P S fns regionLen creations I) f env none e.id hs o) :
    FuncMotive B P S fns regionLen creations I g vs hs o := by
  intro r fid G s w args effects rest hchk hfid hg hbd ha hec hrel
  subst hg
  have liftSpecial (hsp : specialZeroRetOk B S.module r = true)
      (hpst : FuncPost B P regionLen creations I r fid args effects rest G s w o) :
      FuncPostZ (zeroRetSyms B S.module) B P regionLen creations I r fid args effects rest G s w o := by
    refine ⟨fun vals hs' heq => ?_, hpst.2⟩
    obtain ⟨G', v, s', w', h1, h2, h3, h4, h5, h6⟩ := hpst.1 vals hs' heq
    refine ⟨G', v, s', w', h1, h2, fun hz => ?_, h3, h4, h5, h6⟩
    rcases specialZeroRetOk_spec hsp hz hf with hb0 | hnr
    · rw [hb0, Nat.add_zero] at h2; exact h2
    · exact absurd heq (execBlocks_noRet hnr hr vals hs')
  rcases checkFnB_cases hchk with ⟨sh, hsh⟩ | ⟨hsp, hlib | hssw | hheap⟩
  · exact shapeFunc_sound hsh hfid hf he hp ihr hbd ha hec hrel
  · exact liftSpecial hsp (libFunc_sound hlib hfid hbd ha hec hrel (.mk hf he hp hr))
  · exact liftSpecial hsp (SolSlotWrite.solSlotWrite_sound hssw hfid
      (fun r' fid' vs' hs' o' hr' hfid' hfm => fun G' s' w' args' effects' rest' hbd' ha' hec' hrel' =>
        let hp := hfm r' fid' G' s' w' args' effects' rest'
          (checkFnB_of_checkFnsB hall hr' (FnRec.isHeap_of_func? hfid')) hfid' rfl hbd' ha' hec' hrel'
        ⟨fun vals hs' heq =>
          let ⟨G'', v, s'', w'', h1, h2, _, h3, h4, h5, h6⟩ := hp.1 vals hs' heq
          ⟨G'', v, s'', w'', h1, h2, h3, h4, h5, h6⟩, hp.2⟩)
      hbd ha hrel (.mk hf he hp hrm))
  · exact liftSpecial hsp (heapFunc_sound hheap hfid hbd ha hec hrel (.mk hf he hp hr))

/-- **`funcSim`, by mutual induction on H's derivations**: a run of a function `checkFn` accepts, a run of its blocks
    from its prologue or its one block, and a run of that block's statements from a statement boundary, each give the
    spec's steps (`FuncMotive`, `BlocksMotive`, `BodyMotive`), every record of `fns` accepted with `fns` (`checkFns`).
    A call's callee runs in a part of the caller's derivation, so its hypothesis is the induction's, whatever calls
    whom among `fns`. -/
theorem funcSim_all {B : Budgets} {P : Program} {fns : List FnRec} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {S : HSection} {g : String} {vs : List Fe.Sonatina.H.Val} {st : Fe.Sonatina.H.State}
    {out : FOut} (hall : checkFnsB B P S.module fns = true) (h : ExecFunc S I g vs st out) :
    FuncMotive B P S fns regionLen creations I g vs st out :=
  (ExecFunc.rec
    (motive_1 := fun env stmts hs o _ =>
      BodyMotive B S.module.structs (zeroRetSyms B S.module) P fns regionLen creations I env stmts hs o ∧
      ExecBodyM S I (FuncMotive B P S fns regionLen creations I) env stmts hs o)
    (motive_2 := fun f env prev id hs o _ =>
      BlocksMotive B P S fns regionLen creations I f env prev id hs o ∧
      ExecBlocksM S I (FuncMotive B P S fns regionLen creations I) f env prev id hs o)
    (motive_3 := fun g vs hs o _ =>
      FuncMotive B P S fns regionLen creations I g vs hs o ∧
      ExecFuncM S I (FuncMotive B P S fns regionLen creations I) g vs hs o)
    (by intros; exact ⟨.nil, .nil⟩)
    (by intro _ _ _ _ _ _ _ _ hi hbv _ ih; exact ⟨.inst (.step hi hbv) ih.1, .step hi hbv ih.2⟩)
    (by intro _ _ _ _ _ hi; exact ⟨.instHalt (.exit hi), .exit hi⟩)
    (by intro _ _ _ _ hi; exact ⟨.instHalt (.ub hi), .ub hi⟩)
    (by intro _ _ _ _ _ _ _ _ _ _ hsi hn ha hf hbv _ ih; exact ⟨.inst (.alloca hsi hn ha hf hbv) ih.1, .alloca hsi hn ha hf hbv ih.2⟩)
    (by intro _ _ _ _ _ _ _ _ _ _ hsi hn ha hf hbv _ ih; exact ⟨.inst (.objAlloc hsi hn ha hf hbv) ih.1, .objAlloc hsi hn ha hf hbv ih.2⟩)
    (by intro _ _ _ _ _ _ _ _ _ _ hsi hv hsc hbud ha hf hbv _ ih; exact ⟨.inst (.malloc hsi hv hsc hbud ha hf hbv) ih.1, .malloc hsi hv hsc hbud ha hf hbv ih.2⟩)
    (by intro _ _ _ _ _ _ hsi hv hsc hbud; exact ⟨.instHalt (.exhausted hsi hv hsc hbud), .exhausted hsi hv hsc hbud⟩)
    (by intro _ _ _ _ _ _ _ _ _ _ _ hsi ha hcall hbv _ ihc ih; exact ⟨.call hall hsi ha hcall hbv ihc.1 ih.1, .call hsi ha ihc.1 ihc.2 hbv ih.2⟩)
    (by intro _ _ _ _ _ _ _ _ hsi ha hcall ihc; exact ⟨.callHalt hall hsi ha hcall ihc.1, .callHalt hsi ha ihc.1 ihc.2⟩)
    (by intro _ _ _ _ _ _ _ _ _ _ _ hb he hbody ht _ ihb ihr; exact ⟨.goto hb he hbody ht ihb.1 ihr.1, .goto hb he ihb.2 ht ihr.2⟩)
    (by intro _ _ _ _ _ _ _ _ _ _ hb he hbody ht ihb; exact ⟨.ret hb he hbody ht ihb.1, .ret hb he ihb.2 ht⟩)
    (by intro _ _ _ _ _ _ _ _ _ _ hb he hbody ht ihb; exact ⟨.halt hb he hbody ht ihb.1, .halt hb he ihb.2 ht⟩)
    (by intro _ _ _ _ _ _ _ _ hb he hbody ihb; exact ⟨.bodyHalt hb he hbody ihb.1, .bodyHalt hb he ihb.2⟩)
    (by intro _ _ _ _ _ _ _ hf he hp hr ihr; exact ⟨.mk hall hf he hp hr ihr.1 ihr.2, .mk hf he hp ihr.2⟩) h).1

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
  let hres := funcSim_all (regionLen := regionLen) (creations := creations) hall h r f G s w args effects rest hc hf rfl hbd ha hec hs
  ⟨fun vals st' heq =>
    let ⟨G', v, s', w', h1, h2, _, h3, h4, h5, h6⟩ := hres.1 vals st' heq
    ⟨G', v, s', w', h1, h2, h3, h4, h5, h6⟩, hres.2⟩

/-- Budgeted checker soundness (`checkFn_soundB`). -/
theorem checkFn_soundB {B : Budgets} {P : Program} {U : HModule} {fs : List FnRec} {r : FnRec}
    (hc : checkFnsB B P U fs = true) (hr : r ∈ fs) : FuncSimB B P U r := by
  intro S hS f hf regionLen creations I vs st out h W s w args effects rest hbd ha hec hs
  subst hS
  exact funcSimB hc (checkFnB_of_checkFnsB hc hr (FnRec.isHeap_of_func? hf)) hf h hbd ha hec hs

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
    simp [checkFnBZ, checkFn, shapeOf, zeroRetSyms] at h' ⊢
    simp [h']
  have hcB : checkFnB [] P S.module fns r = true := by
    simp [checkFnB, checkFnBZ, checkFn, shapeOf, zeroRetSyms] at hc ⊢
    simp [hc]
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
