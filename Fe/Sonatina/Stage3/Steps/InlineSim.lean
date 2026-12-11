import Fe.Sonatina.Stage3.Steps.InlineCall

/-!
# The simulation of a full site (`s4/inline`)

The caller after a full site (`fraw f R`, before a never-returning callee's region is deleted) refines the caller, the
input's calls answered by the module before the site (`raw_funcSimAt`).  The output's block states are related to the
input's by one of three relations:

- `QOut`: the output is at a block of the caller other than the copies and the continuation, and so is the input, at the
  same block; the environments are related by `OutEnv`; the output came from the continuation where the input came from
  the call's block; the stable results' entries hold in the input at the end of the block it came from
  (`AliasGen.AliasBlk`), kept along the input's run (`alias_zero`, `alias_stmt`, `alias_edge`) and completed by the
  call, whose result is the value its stand-in had before it (`contStep`);
- `QCopy`: the output is in the copied region, the input still at the start of the call's block (`AtCall`: it can enter
  the block, run the statements before the call and evaluate the arguments); the callee runs alongside from its entry
  to a block state related to the output's by `CopyEnv`;
- `QCont`: the output is at the continuation, the callee has returned.

The output's block from `QOut` is matched by one input block (`outStep`, `callStep`), from `QCopy` by none (the callee's
block, `copyStep`), from `QCont` by the input's call block, with the callee's whole run as its call (`contStep`).
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open OptFacts (IdRun InlineSite InlineShape)

/-- The caller after a full site, before the region of a never-returning callee is deleted. -/
def fraw (f : HFunc) (R : Raw) : HFunc := { f with blocks := R.blocks f }

/-- The output's environment agrees with the input's on the caller's ids that are no results. -/
def OutEq (keys rs : List Nat) (e' e : H.HEnv) : Prop := ∀ y ∈ keys, y ∉ rs → e'[y]? = e[y]?

section facts

variable {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}

/-- The phis of a block of the caller: their results are ids of the caller and no results; their operands are ids of the
    caller; their incoming blocks are not the continuation. -/
theorem Raw.OkW.phis (h : R.OkW structs f g Tf Tg) {B : HBlock} (hB : B ∈ f.blocks) :
    ∀ φ ∈ B.phis, φ.dst ∈ f.ids ∧ φ.dst ∉ R.rsIds ∧ ∀ q ∈ φ.incoming, (∀ x ∈ q.1.ids, x ∈ f.ids) ∧ q.2 ≠ R.c := by
  have hin := HFunc.blockIn hB
  obtain ⟨-, -, hphi, -, -⟩ := call_unique h.hpf h.mem h.body
  intro φ hφ
  refine ⟨hin.phiDst φ hφ, hphi B hB φ hφ, fun q hq => ⟨hin.phiOps φ hφ q hq, ?_⟩⟩
  have := lt_nextBlock (inc_mem_blockLabels hB hφ hq)
  have := h.cfresh.1
  omega

/-- A statement of a block of the caller other than the call's. -/
theorem Raw.OkW.stmts (h : R.OkW structs f g Tf Tg) {B : HBlock} (hB : B ∈ f.blocks) (hne : B.id ≠ R.b.id) :
    ∀ s ∈ B.body, StmtIn f.ids R.rsIds s := by
  have hin := HFunc.blockIn hB
  obtain ⟨-, -, -, hother, -⟩ := call_unique h.hpf h.mem h.body
  exact fun s hs => ⟨hin.ops s hs, fun d hd => ⟨hin.dsts s hs d hd, hother B hB hne s hs d hd⟩⟩

/-- A statement of the call's block before or after the call. -/
theorem Raw.OkW.prePost (h : R.OkW structs f g Tf Tg) : ∀ s ∈ R.pre ++ R.post, StmtIn f.ids R.rsIds s := by
  have hin := HFunc.blockIn h.mem
  obtain ⟨-, -, -, -, hpp⟩ := call_unique h.hpf h.mem h.body
  intro s hs
  have hsb : s ∈ R.b.body := by
    rw [h.body]
    rcases List.mem_append.mp hs with hs | hs
    · exact List.mem_append_left _ hs
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hs)
  exact ⟨hin.ops s hsb, fun d hd => ⟨hin.dsts s hsb d hd, hpp s hs d hd⟩⟩

theorem Raw.OkW.termOps (_h : R.OkW structs f g Tf Tg) {B : HBlock} (hB : B ∈ f.blocks) :
    ∀ o ∈ B.term.ops, ∀ x ∈ o.ids, x ∈ f.ids :=
  (HFunc.blockIn hB).term

theorem Raw.OkW.ids_lt (_h : R.OkW structs f g Tf Tg) {x : Nat} (hx : x ∈ f.ids) : x < nextVal f := lt_nextVal hx

/-- The statements before the call, in the call's block. -/
theorem Raw.OkW.pre_get (h : R.OkW structs f g Tf Tg) {j : Nat} {s : HStmt} (hj : R.pre[j]? = some s) :
    R.b.body[0 + j]? = some s := by
  rw [Nat.zero_add, h.body, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
  exact hj

/-- The statements after the call, in the call's block. -/
theorem Raw.OkW.post_get (h : R.OkW structs f g Tf Tg) {j : Nat} {s : HStmt} (hj : R.post[j]? = some s) :
    R.b.body[R.pre.length + 1 + j]? = some s := by
  rw [h.body, List.getElem?_append_right (by omega), show R.pre.length + 1 + j - R.pre.length = j + 1 by omega]
  simpa using hj

theorem Raw.OkW.len_b (h : R.OkW structs f g Tf Tg) : R.b.body.length = R.pre.length + 1 + R.post.length := by
  rw [h.body]; simp; omega

/-- A statement of the caller other than the call keeps the stable results' entries: it defines none of the results. -/
theorem Raw.OkW.alias_stmt (h : R.OkW structs f g Tf Tg) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (Tf.reach.find? b).isSome = true) {k : Nat} {s : HStmt} (hs : blk.body[k]? = some s)
    (hin : StmtIn f.ids R.rsIds s) {structs' : List (String × List Ty)} {e e₁ : H.HEnv} {vals : List H.Val}
    (hα : AliasGen.AliasPointW f Tf (R.stable (nextVal f)) b k e) (hbv : H.bindVals structs' e s.dsts vals = some e₁) :
    AliasGen.AliasPointW f Tf (R.stable (nextVal f)) b (k + 1) e₁ :=
  AliasGen.alias_succ_idxW h.hpf h.located.mix hb hr hs hα hbv fun _ _ hl _ hj => by
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hj
    exact absurd (stable_key hl) (hin.2 d (List.mem_of_getElem? hd)).2

end facts

/-! ## One block of the output outside the copied region -/

section step

variable {cx : H.Ctx} {I : Ethereum.ExecutionEnv} {P : String → Option HFunc} {f g : HFunc} {Tf Tg : Steps.DomTree}
  {R : Raw} {C' : CallRel (HLang cx I)}

theorem fraw_block (f : HFunc) (R : Raw) (x : Nat) : hSyn.block? (fraw f R) x = (R.blocks f).find? (·.id == x) := rfl

theorem Raw.OkW.block_fix (hok : R.OkW cx.structs f g Tf Tg) {B : HBlock} (hbx : f.block? B.id = some B)
    (hB : B ∈ f.blocks) (hne : B.id ≠ R.b.id) : hSyn.block? (fraw f R) B.id = some (R.fix B) := by
  rw [fraw_block, hok.block_out (hok.lt_of_mem hB)]
  unfold HFunc.block? at hbx
  rw [hbx]
  simp [hne]

theorem Raw.OkW.block_b (hok : R.OkW cx.structs f g Tf Tg) : hSyn.block? (fraw f R) R.b.id = some (R.fix R.b') := by
  rw [fraw_block, hok.block_out hok.b_lt]
  have := block_of_mem hok.hpf hok.mem
  unfold HFunc.block? at this
  rw [this]
  simp

/-- The previous blocks of the two runs, as `outEnter` takes them, for a block of the caller. -/
theorem prev_conv {b c x : Nat} {succs : List Nat} {p' p : Option Nat}
    (h : (p' = p ∧ ∀ q, p = some q → q ≠ c ∧ q ≠ b) ∨ (p' = some c ∧ p = some b ∧ x ∈ succs)) :
    (p' = p ∧ ∀ q, p = some q → q ≠ c ∧ (succs.contains x = true → q ≠ b)) ∨
      (p' = some c ∧ p = some b ∧ succs.contains x = true) := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
  · exact .inl ⟨h₁, fun q hq => ⟨(h₂ q hq).1, fun _ => (h₂ q hq).2⟩⟩
  · exact .inr ⟨h₁, h₂, List.contains_iff_mem.mpr h₃⟩

/-- The input's run of the statements of a block of the caller from statement `k₀` on (not the call), matched by the
    output's run of them substituted, keeping the stable results' entries. -/
theorem Raw.OkW.outRun (hok : R.OkW cx.structs f g Tf Tg) (hC : CallLe (Rel.eq (HLang cx I)) C' (ExecFunc (HLang cx I) P))
    {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hr : (Tf.reach.find? b).isSome = true)
    {body : List HStmt} {k₀ : Nat} (hget : ∀ {j s}, body[j]? = some s → blk.body[k₀ + j]? = some s)
    (hin : ∀ s ∈ body, StmtIn f.ids R.rsIds s) {e₁' e₁ : H.HEnv} {st : H.State} {o' : (HLang cx I).BO}
    (he : OutEnv f.ids R.rsIds (R.stable (nextVal f)) R.sub e₁' e₁)
    (hα : AliasGen.AliasPointW f Tf (R.stable (nextVal f)) b k₀ e₁)
    (h : ExecBodyO (HLang cx I) C' e₁' (body.map (HStmt.mapOps R.sub)) st o') :
    ∃ o, ExecBodyO (HLang cx I) (ExecFunc (HLang cx I) P) e₁ body st o ∧
      OutRes f.ids R.rsIds (R.stable (nextVal f)) R.sub
        (AliasGen.AliasPointW f Tf (R.stable (nextVal f)) b (k₀ + body.length)) o' o :=
  outBody (k₀ := k₀) hok.subOk hC (fun k e => AliasGen.AliasPointW f Tf (R.stable (nextVal f)) b k e) hin
    (fun _ _ _ hj hA => AliasGen.stmt_agreeW hok.hpf (hok.located.covered hok.hpf) hb hr (hget hj) hA)
    (fun _ s _ _ _ hj hA hbv => hok.alias_stmt hb hr (hget hj) (hin s (List.mem_of_getElem? hj)) hA hbv) hα he h

/-- Entering a block of the caller (fixed in the output): the phis read as through the stable results' entries, and
    the entries hold before the first statement. -/
theorem Raw.OkW.enterOut (hok : R.OkW cx.structs f g Tf Tg) {B : HBlock} (hB : B ∈ f.blocks) (hbx : f.block? B.id = some B)
    {e' e : H.HEnv} {p' p : Option Nat} (he : OutEnv f.ids R.rsIds (R.stable (nextVal f)) R.sub e' e)
    (hinv : BlockInvW f Tf cx.structs e p B.id) (ha : AliasGen.AliasBlkW f Tf (R.stable (nextVal f)) e p) {retg : Bool}
    (hprev : (p' = p ∧ ∀ q, p = some q → q ≠ R.c ∧ (retg = true → q ≠ R.b.id)) ∨
      (p' = some R.c ∧ p = some R.b.id ∧ retg = true))
    {blk' : HBlock} (hphis : blk'.phis = (if retg then B.phis.map (retarget R.b.id R.c) else B.phis).map (mapPhi R.sub))
    {e₁' : H.HEnv} (h : (HLang cx I).enter e' p' blk' = some e₁') :
    ∃ e₁, (HLang cx I).enter e p B = some e₁ ∧ OutEnv f.ids R.rsIds (R.stable (nextVal f)) R.sub e₁' e₁ ∧
      AliasGen.AliasPointW f Tf (R.stable (nextVal f)) B.id 0 e₁ := by
  have hRphi : ∀ φ ∈ B.phis, ∀ q ∈ φ.incoming, p = some q.2 →
      H.evalOp e (ImmFold.aliasOp (R.stable (nextVal f)) q.1) = H.evalOp e q.1 := by
    intro φ hφ q hq hpq
    cases p with
    | none => cases hpq
    | some p₀ => exact AliasGen.phi_agreeW hok.hpf (hok.located.covered hok.hpf) hbx hinv ha φ hφ q hq hpq
  obtain ⟨e₁, he₁, hr₁⟩ := outEnter hok.subOk (hok.phis hB) hprev he hRphi hphis h
  exact ⟨e₁, he₁, hr₁, AliasGen.alias_zeroW hok.hpf hok.located.located hbx hinv ha ((enter_eq cx I e p B).trans he₁)⟩

/-- A block of the caller other than the call's, fixed, is matched by the caller's block. -/
theorem outStep (hok : R.OkW cx.structs f g Tf Tg) (hC : CallLe (Rel.eq (HLang cx I)) C' (ExecFunc (HLang cx I) P))
    {B : HBlock} (hB : B ∈ f.blocks) (hbx : f.block? B.id = some B) (hne : B.id ≠ R.b.id)
    {e' e : H.HEnv} {p' p : Option Nat} {st : H.State} (he : OutEnv f.ids R.rsIds (R.stable (nextVal f)) R.sub e' e)
    (hinv : BlockInvW f Tf cx.structs e p B.id) (ha : AliasGen.AliasBlkW f Tf (R.stable (nextVal f)) e p)
    (hprev : (p' = p ∧ ∀ q, p = some q → q ≠ R.c ∧ q ≠ R.b.id) ∨
      (p' = some R.c ∧ p = some R.b.id ∧ B.id ∈ R.b.term.succs))
    {n' : Next (HLang cx I)} (h : OneBlock (HLang cx I) C' (fraw f R) (e', p', B.id, st) n') :
    (∃ x, (HLang cx I).Excuse x ∧
      OneBlock (HLang cx I) (ExecFunc (HLang cx I) P) f (e, p, B.id, st) (.done (.halt x))) ∨
    (∃ n, OneBlock (HLang cx I) (ExecFunc (HLang cx I) P) f (e, p, B.id, st) n ∧
      match n', n with
      | .next (e₂', p₂', d', st₂'), .next (e₂, p₂, d, st₂) => d' = d ∧ st₂' = st₂ ∧ p₂' = some B.id ∧
          p₂ = some B.id ∧ OutEnv f.ids R.rsIds (R.stable (nextVal f)) R.sub e₂' e₂ ∧ d ∈ B.term.succs ∧
          AliasGen.AliasBlkW f Tf (R.stable (nextVal f)) e₂ (some B.id)
      | .done o', .done o => o' = o
      | _, _ => False) := by
  have hs := hok.subOk
  have hCov := hok.located.covered hok.hpf
  have hr := hinv.reach
  have hlook := hok.block_fix hbx hB hne
  have hprev' := prev_conv hprev
  have hstm := hok.stmts hB hne
  have hto := hok.termOps hB
  have hget : ∀ {j : Nat} {s : HStmt}, B.body[j]? = some s → B.body[0 + j]? = some s := fun hj => by
    rw [Nat.zero_add]; exact hj
  cases h with
  | goto hb he₁' hbody ht =>
    rw [hlook] at hb; cases hb
    obtain ⟨e₁, he₁, hr₁, hα₁⟩ := hok.enterOut hB hbx he hinv ha hprev' rfl he₁'
    obtain ⟨o, ho, hres⟩ := hok.outRun hC hbx hr hget hstm hr₁ hα₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, -⟩ | ⟨e₂', e₂, st₂, ho', rfl, hr₂, hα₂⟩
    · exact .inl ⟨x, hx, .bodyHalt hbx he₁ ho⟩
    · cases hx
    · cases ho'
      rw [Nat.zero_add] at hα₂
      have ht' := outTerm hs hto hr₂ (AliasGen.term_agreeW hok.hpf hCov hbx hr hα₂) ht
      obtain ⟨hgo, rfl⟩ := hTRes_goto ht'
      exact .inr ⟨_, .goto hbx he₁ ho ht', rfl, rfl, rfl, rfl, hr₂, stepTerm_goto hgo, AliasGen.alias_edgeW hbx hα₂⟩
  | ret hb he₁' hbody ht =>
    rw [hlook] at hb; cases hb
    obtain ⟨e₁, he₁, hr₁, hα₁⟩ := hok.enterOut hB hbx he hinv ha hprev' rfl he₁'
    obtain ⟨o, ho, hres⟩ := hok.outRun hC hbx hr hget hstm hr₁ hα₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, -⟩ | ⟨e₂', e₂, st₂, ho', rfl, hr₂, hα₂⟩
    · exact .inl ⟨x, hx, .bodyHalt hbx he₁ ho⟩
    · cases hx
    · cases ho'
      rw [Nat.zero_add] at hα₂
      exact .inr ⟨_, .ret hbx he₁ ho (outTerm hs hto hr₂ (AliasGen.term_agreeW hok.hpf hCov hbx hr hα₂) ht), rfl⟩
  | halt hb he₁' hbody ht =>
    rw [hlook] at hb; cases hb
    obtain ⟨e₁, he₁, hr₁, hα₁⟩ := hok.enterOut hB hbx he hinv ha hprev' rfl he₁'
    obtain ⟨o, ho, hres⟩ := hok.outRun hC hbx hr hget hstm hr₁ hα₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, -⟩ | ⟨e₂', e₂, st₂, ho', rfl, hr₂, hα₂⟩
    · exact .inl ⟨x, hx, .bodyHalt hbx he₁ ho⟩
    · cases hx
    · cases ho'
      rw [Nat.zero_add] at hα₂
      exact .inr ⟨_, .halt hbx he₁ ho (outTerm hs hto hr₂ (AliasGen.term_agreeW hok.hpf hCov hbx hr hα₂) ht), rfl⟩
  | bodyHalt hb he₁' hbody =>
    rw [hlook] at hb; cases hb
    obtain ⟨e₁, he₁, hr₁, hα₁⟩ := hok.enterOut hB hbx he hinv ha hprev' rfl he₁'
    obtain ⟨o, ho, hres⟩ := hok.outRun hC hbx hr hget hstm hr₁ hα₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, rfl⟩ | ⟨e₂', e₂, st₂, ho', -, -⟩
    · exact .inl ⟨x, hx, .bodyHalt hbx he₁ ho⟩
    · cases hx; exact .inr ⟨_, .bodyHalt hbx he₁ ho, rfl⟩
    · cases ho'

/-- The call's block, cut at the call: the input enters the call's block and runs the statements before the call as the
    output does, then the output jumps into the copy; or both halt. -/
theorem callStep (hok : R.OkW cx.structs f g Tf Tg) (hC : CallLe (Rel.eq (HLang cx I)) C' (ExecFunc (HLang cx I) P))
    {e' e : H.HEnv} {p' p : Option Nat} {st : H.State} (he : OutEnv f.ids R.rsIds (R.stable (nextVal f)) R.sub e' e)
    (hinv : BlockInvW f Tf cx.structs e p R.b.id) (ha : AliasGen.AliasBlkW f Tf (R.stable (nextVal f)) e p)
    (hprev : (p' = p ∧ ∀ q, p = some q → q ≠ R.c ∧ q ≠ R.b.id) ∨
      (p' = some R.c ∧ p = some R.b.id ∧ R.b.id ∈ R.b.term.succs))
    {n' : Next (HLang cx I)} (h : OneBlock (HLang cx I) C' (fraw f R) (e', p', R.b.id, st) n') :
    (∃ x, (HLang cx I).Excuse x ∧
      OneBlock (HLang cx I) (ExecFunc (HLang cx I) P) f (e, p, R.b.id, st) (.done (.halt x))) ∨
    (∃ x, n' = .done (.halt x) ∧
      OneBlock (HLang cx I) (ExecFunc (HLang cx I) P) f (e, p, R.b.id, st) (.done (.halt x))) ∨
    (∃ e₂' e₁ epre stpre, n' = .next (e₂', some R.b.id, R.E, stpre) ∧ (HLang cx I).enter e p R.b = some e₁ ∧
      ExecBodyO (HLang cx I) (ExecFunc (HLang cx I) P) e₁ R.pre st (.cont epre stpre) ∧
      OutEnv f.ids R.rsIds (R.stable (nextVal f)) R.sub e₂' epre ∧
      AliasGen.AliasPointW f Tf (R.stable (nextVal f)) R.b.id R.pre.length epre) := by
  have hlook := hok.block_b
  have hbx := block_of_mem hok.hpf hok.mem
  have hr := hinv.reach
  have hprev' := prev_conv hprev
  have hpre : ∀ s ∈ R.pre, StmtIn f.ids R.rsIds s := fun s hs' => hok.prePost s (List.mem_append_left _ hs')
  have hent : ∀ {e₁' : H.HEnv}, (HLang cx I).enter e' p' (R.fix R.b') = some e₁' →
      ∃ e₁, (HLang cx I).enter e p R.b = some e₁ ∧ OutEnv f.ids R.rsIds (R.stable (nextVal f)) R.sub e₁' e₁ ∧
        AliasGen.AliasPointW f Tf (R.stable (nextVal f)) R.b.id 0 e₁ :=
    fun h => hok.enterOut hok.mem hbx he hinv ha hprev' rfl h
  have hhalt : ∀ {e₁ : H.HEnv} {x : H.Outcome}, (HLang cx I).enter e p R.b = some e₁ →
      ExecBodyO (HLang cx I) (ExecFunc (HLang cx I) P) e₁ R.pre st (.halt x) →
      OneBlock (HLang cx I) (ExecFunc (HLang cx I) P) f (e, p, R.b.id, st) (.done (.halt x)) := by
    intro e₁ x he₁ ho
    refine .bodyHalt hbx he₁ ?_
    show ExecBodyO (HLang cx I) (ExecFunc (HLang cx I) P) e₁ R.b.body st _
    rw [hok.body]
    exact ExecBodyO.append_halt ho
  have hterm : ∀ {env : H.HEnv} {st₂ : H.State} {r : TRes H.Val H.State H.Outcome},
      hTRes st₂ (H.stepTerm I env st₂ (R.fix R.b').term) = some r → r = .goto R.E st₂ := by
    intro env st₂ r h
    simp [Raw.fix, fixBlock, Raw.b', HTerm.mapOps, Term.mapOps, H.stepTerm, hTRes] at h
    exact h.symm
  cases h with
  | goto hb he₁' hbody ht =>
    rw [hlook] at hb; cases hb
    obtain ⟨e₁, he₁, hr₁, hα₁⟩ := hent he₁'
    obtain ⟨o, ho, hres⟩ := hok.outRun hC hbx hr hok.pre_get hpre hr₁ hα₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, -⟩ | ⟨e₂', e₂, st₂, ho', rfl, hr₂, hα₂⟩
    · exact .inl ⟨x, hx, hhalt he₁ ho⟩
    · cases hx
    · cases ho'
      have := hterm ht
      cases this
      rw [Nat.zero_add] at hα₂
      exact .inr (.inr ⟨_, e₁, e₂, _, rfl, he₁, ho, hr₂, hα₂⟩)
  | ret hb he₁' hbody ht =>
    rw [hlook] at hb; cases hb
    cases hterm ht
  | halt hb he₁' hbody ht =>
    rw [hlook] at hb; cases hb
    cases hterm ht
  | bodyHalt hb he₁' hbody =>
    rw [hlook] at hb; cases hb
    obtain ⟨e₁, he₁, hr₁, hα₁⟩ := hent he₁'
    obtain ⟨o, ho, hres⟩ := hok.outRun hC hbx hr hok.pre_get hpre hr₁ hα₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, rfl⟩ | ⟨e₂', e₂, st₂, ho', -, -⟩
    · exact .inl ⟨x, hx, hhalt he₁ ho⟩
    · cases hx; exact .inr (.inl ⟨_, rfl, hhalt he₁ ho⟩)
    · cases ho'

theorem relabelR_goto {β : Nat → Nat} {r : TRes H.Val H.State H.Outcome} {d' : Nat} {st : H.State}
    (h : relabelR β r = .goto d' st) : ∃ d, r = .goto d st ∧ d' = β d := by
  cases r with
  | goto d st₀ =>
    simp only [relabelR, Cfg.TRes.goto.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨d, rfl, rfl⟩
  | ret vs st₀ => cases h
  | halt x => cases h

theorem relabelR_other {β : Nat → Nat} {r r' : TRes H.Val H.State H.Outcome} (h : relabelR β r = r')
    (hr : ∀ d st, r' ≠ .goto d st) : r = r' := by
  cases r with
  | goto d st₀ => exact absurd h.symm (hr _ _)
  | ret vs st₀ => exact h
  | halt x => exact h

/-- What `copyOk` says of a block. -/
theorem copyOk_spec {ps : List (Nat × Ty)} {vals blks : List IdRun} {cont : Option Nat} {returns : List Nat}
    {B : HBlock} (h : copyOk ps vals blks cont returns B = true) :
    (∀ φ ∈ B.phis, defOk ps vals φ.dst = true ∧ ∀ q ∈ φ.incoming, known ps vals q.1 = true ∧
      (runMap blks q.2).isSome = true) ∧
    (∀ s ∈ B.body, (∀ d ∈ s.dsts, defOk ps vals d.1 = true) ∧ ∀ o ∈ s.inst.ops, known ps vals o = true) ∧
    (∀ o ∈ B.term.ops, known ps vals o = true) ∧ (∀ d ∈ B.term.succs, (runMap blks d).isSome = true) ∧
    (∀ os, B.term = .base (.ret os) → cont.isSome = true ∧ B.id ∈ returns) := by
  unfold copyOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hph, hbody⟩, hops⟩, hsucc⟩, hret⟩ := h
  refine ⟨fun φ hφ => ?_, fun s hs => ?_, hops, hsucc, fun os hos => ?_⟩
  · exact hph φ hφ
  · exact hbody s hs
  · rw [hos] at hret
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hret
    exact hret

/-- One copied block: the callee's block, run alongside, goes where the copy goes (its copy), returns where the copy jumps
    to the continuation, or halts as the copy halts. -/
theorem copyStep (hok : R.OkW cx.structs f g Tf Tg) (hC : CallLe (Rel.eq (HLang cx I)) C' (ExecFunc (HLang cx I) P))
    (hargs : ∀ a ∈ R.args, ∀ x ∈ a.ids, x < nextVal f) {B : Nat} (hB : (runMap R.blks B).isSome = true)
    {eg e' : H.HEnv} {q p' : Option Nat} {st : H.State} (hinv : BlockInvW g Tg cx.structs eg q B)
    (hc : CopyEnv g.params R.args R.vals eg e')
    (hq : (q = none ∧ p' = some R.b.id ∧ ∃ e₀, g.blocks.head? = some e₀ ∧ B = e₀.id) ∨
      ∃ q₀, q = some q₀ ∧ (runMap R.blks q₀).isSome = true ∧ p' = some (nu R.blks q₀))
    {n' : Next (HLang cx I)} (h : OneBlock (HLang cx I) C' (fraw f R) (e', p', nu R.blks B, st) n') :
    (∃ x, (HLang cx I).Excuse x ∧ OneBlock (HLang cx I) (ExecFunc (HLang cx I) P) g (eg, q, B, st) (.done (.halt x))) ∨
    (∃ x, n' = .done (.halt x) ∧
      OneBlock (HLang cx I) (ExecFunc (HLang cx I) P) g (eg, q, B, st) (.done (.halt x))) ∨
    (∃ e₂' eg₂ d st₂, n' = .next (e₂', some (nu R.blks B), nu R.blks d, st₂) ∧
      OneBlock (HLang cx I) (ExecFunc (HLang cx I) P) g (eg, q, B, st) (.next (eg₂, some B, d, st₂)) ∧
      CopyEnv g.params R.args R.vals eg₂ e₂' ∧ Keep (nextVal f) e' e₂' ∧ (runMap R.blks d).isSome = true) ∨
    (∃ e₂' st₂ blkB os rvals, n' = .next (e₂', some (nu R.blks B), R.c, st₂) ∧
      OneBlock (HLang cx I) (ExecFunc (HLang cx I) P) g (eg, q, B, st) (.done (.ret rvals st₂)) ∧
      g.block? B = some blkB ∧ blkB.term = .base (.ret os) ∧ B ∈ R.returns ∧
      os.mapM (fun o => H.evalOp e₂' (sigma g.params R.args R.vals o)) = some rvals ∧
      List.Forall₂ (fun o v => ∀ x ty, o = .var x → g.Decl x ty → v.fitsIn cx.structs ty = true) os rvals ∧
      Keep (nextVal f) e' e₂') := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hB
  have hnu : nu R.blks B = z := by simp [nu, hz]
  obtain ⟨blk, hgb, hcok, hlook⟩ := hok.block_copy (runPairs_of_runMap hz)
  rw [← hnu] at hlook
  have hlook' : hSyn.block? (fraw f R) (nu R.blks B) = some (copyBlock (sigma g.params R.args R.vals) (nu R.vals)
      (nu R.blks) R.c (nu R.blks B) blk) := hlook
  obtain ⟨hph, hbd, hops, hsucc, hret⟩ := copyOk_spec hcok
  have hpg := hok.hpg
  have hl := hok.arity
  have hr := hinv.reach
  have hq' : (q = none ∧ blk.phis = []) ∨ ∃ q₀, q = some q₀ ∧ (runMap R.blks q₀).isSome = true ∧
      p' = some (nu R.blks q₀) := by
    rcases hq with ⟨rfl, -, e₀, he₀, rfl⟩ | h'
    · left
      refine ⟨rfl, ?_⟩
      have he₀m : e₀ ∈ g.blocks := List.mem_of_mem_head? he₀
      rw [block_of_mem hpg he₀m] at hgb
      cases hgb
      have hcfg := hPreWith_cfgOk hpg
      unfold Func.cfgOk at hcfg
      rw [skel_head g he₀] at hcfg
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hcfg
      simpa [H.HBlock.skel] using hcfg.1.1
    · exact .inr h'
  have hent : ∀ {e₁' : H.HEnv}, (HLang cx I).enter e' p' (copyBlock (sigma g.params R.args R.vals) (nu R.vals)
      (nu R.blks) R.c (nu R.blks B) blk) = some e₁' → ∃ eg₁, (HLang cx I).enter eg q blk = some eg₁ ∧
      CopyEnv g.params R.args R.vals eg₁ e₁' ∧ Keep (nextVal f) e' e₁' ∧ PointInvW g Tg cx.structs B 0 eg₁ :=
    fun h => copyEnter hpg hl hok.vfresh hargs hok.bfresh hgb hph hinv hq' hc h
  have hbody' : ∀ {eg₁ e₁' : H.HEnv} {o' : (HLang cx I).BO}, PointInvW g Tg cx.structs B 0 eg₁ →
      CopyEnv g.params R.args R.vals eg₁ e₁' →
      ExecBodyO (HLang cx I) C' e₁' (blk.body.map (copyStmt (sigma g.params R.args R.vals) (nu R.vals))) st o' →
      ∃ o, ExecBodyO (HLang cx I) (ExecFunc (HLang cx I) P) eg₁ blk.body st o ∧
        CopyRes g.params R.args R.vals (nextVal f) g Tg B (0 + blk.body.length) e₁' o' o :=
    fun hpi hc₁ hb => copyBody hC hpg hl hok.vfresh hargs hgb hr hbd blk.body 0 (by simp) hpi hc₁ hb
  cases h with
  | goto hb he₁' hbody ht =>
    rw [hlook'] at hb; cases hb
    obtain ⟨eg₁, heg₁, hc₁, hk₁, hpi₁⟩ := hent he₁'
    obtain ⟨o, ho, hres⟩ := hbody' hpi₁ hc₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, -⟩ | ⟨e₂', eg₂, st₂, ho', rfl, hc₂, hk₂, hpi₂⟩
    · exact .inl ⟨x, hx, .bodyHalt hgb heg₁ ho⟩
    · cases hx
    · cases ho'
      rw [Nat.zero_add] at hpi₂
      rcases copyTermStep hpg hgb hr hpi₂ hops hc₂ ht with ⟨os, rvals, hos, hr', hgt, hm⟩ | ⟨r, hnr, hgt, hr'⟩
      · cases hr'
        have huse := term_usesW hpg hgb hr hpi₂
        have hbid : blk.id = B := by simpa using List.find?_some hgb
        refine .inr (.inr (.inr ⟨_, _, blk, os, rvals, rfl, .ret hgb heg₁ ho hgt, hgb, hos,
          hbid ▸ (hret os hos).2, hm, ?_, hk₁.trans hk₂⟩))
        -- the returned values fit the types the callee declares
        have hos' : os.mapM (H.evalOp eg₂) = some rvals := by
          rw [hos] at hgt
          simp only [H.stepTerm, hTRes] at hgt
          cases hm' : os.mapM (H.evalOp eg₂) with
          | none => rw [hm'] at hgt; cases hgt
          | some vs => rw [hm'] at hgt; simp at hgt; rw [hgt]
        have key : ∀ (l : List Operand) (vs : List H.Val), (∀ o ∈ l, o ∈ os) → l.mapM (H.evalOp eg₂) = some vs →
            List.Forall₂ (fun o v => ∀ x ty, o = .var x → g.Decl x ty → v.fitsIn cx.structs ty = true) l vs := by
          intro l
          induction l with
          | nil => intro vs _ h; simp at h; subst h; exact .nil
          | cons o l ih =>
            intro vs hl h
            rw [List.mapM_cons] at h
            obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨vs', hvs', h⟩ := Option.bind_eq_some_iff.mp h
            simp only [Option.pure_def, Option.some.injEq] at h
            subst h
            refine .cons (fun x ty hx hd => ?_) (ih vs' (fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')) hvs')
            obtain ⟨w, hw, hfit⟩ := huse o (by
              rw [← MemLeg.HTerm.ops_eq_args, hos]
              simpa [HTerm.ops, Term.args] using hl o (List.mem_cons_self ..))
            rw [hv] at hw
            cases hw
            exact hfit x ty hx hd
        exact key os rvals (fun o h => h) hos'
      · obtain ⟨d, rfl, rfl⟩ := relabelR_goto hr'.symm
        obtain ⟨hgo, rfl⟩ := hTRes_goto hgt
        exact .inr (.inr (.inl ⟨_, _, d, _, rfl, .goto hgb heg₁ ho hgt, hc₂, hk₁.trans hk₂,
          hsucc d (stepTerm_goto hgo)⟩))
  | ret hb he₁' hbody ht =>
    rw [hlook'] at hb; cases hb
    obtain ⟨eg₁, heg₁, hc₁, hk₁, hpi₁⟩ := hent he₁'
    obtain ⟨o, ho, hres⟩ := hbody' hpi₁ hc₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, -⟩ | ⟨e₂', eg₂, st₂, ho', rfl, hc₂, hk₂, hpi₂⟩
    · exact .inl ⟨x, hx, .bodyHalt hgb heg₁ ho⟩
    · cases hx
    · cases ho'
      rw [Nat.zero_add] at hpi₂
      rcases copyTermStep hpg hgb hr hpi₂ hops hc₂ ht with ⟨os, rvals, hos, hr', -, -⟩ | ⟨r, hnr, hgt, hr'⟩
      · cases hr'
      · have := relabelR_other hr'.symm (fun d st h => by cases h)
        subst this
        obtain ⟨hgo, -⟩ := hTRes_ret hgt
        obtain ⟨os, hos⟩ := stepTerm_ret hgo
        exact absurd hos (hnr os)
  | halt hb he₁' hbody ht =>
    rw [hlook'] at hb; cases hb
    obtain ⟨eg₁, heg₁, hc₁, hk₁, hpi₁⟩ := hent he₁'
    obtain ⟨o, ho, hres⟩ := hbody' hpi₁ hc₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, -⟩ | ⟨e₂', eg₂, st₂, ho', rfl, hc₂, hk₂, hpi₂⟩
    · exact .inl ⟨x, hx, .bodyHalt hgb heg₁ ho⟩
    · cases hx
    · cases ho'
      rw [Nat.zero_add] at hpi₂
      rcases copyTermStep hpg hgb hr hpi₂ hops hc₂ ht with ⟨os, rvals, hos, hr', -, -⟩ | ⟨r, hnr, hgt, hr'⟩
      · cases hr'
      · have := relabelR_other hr'.symm (fun d st h => by cases h)
        subst this
        exact .inr (.inl ⟨_, rfl, .halt hgb heg₁ ho hgt⟩)
  | bodyHalt hb he₁' hbody =>
    rw [hlook'] at hb; cases hb
    obtain ⟨eg₁, heg₁, hc₁, hk₁, hpi₁⟩ := hent he₁'
    obtain ⟨o, ho, hres⟩ := hbody' hpi₁ hc₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, rfl⟩ | ⟨e₂', eg₂, st₂, ho', -, -⟩
    · exact .inl ⟨x, hx, .bodyHalt hgb heg₁ ho⟩
    · cases hx; exact .inr (.inl ⟨_, rfl, .bodyHalt hgb heg₁ ho⟩)
    · cases ho'

/-! ## The continuation -/

/-- The values of operands read through a map that keeps immediates: an immediate's is its value. -/
theorem mapM_imm {e : H.HEnv} {σ : Operand → Operand} (hσ : ∀ n w, σ (.imm n w) = .imm n w) :
    ∀ {os : List Operand} {vs : List H.Val}, os.mapM (fun o => H.evalOp e (σ o)) = some vs →
      List.Forall₂ (fun o v => ∀ n w, o = .imm n w → v = .int n w) os vs
  | [], vs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact .nil
  | o :: os, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs', hvs', h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    refine .cons (fun n w ho => ?_) (mapM_imm hσ hvs')
    subst ho
    rw [hσ] at hv
    simp only [H.evalOp, Option.some.injEq] at hv
    exact hv.symm

theorem fits_zip {structs : List (String × List Ty)} {g : HFunc} :
    ∀ {os : List Operand} {rs : List (Nat × Ty)} {rvals : List H.Val},
      List.Forall₂ (fun o d => argOk structs g.decls o d.2 = true) os rs →
      List.Forall₂ (fun o v => ∀ x ty, o = .var x → g.Decl x ty → v.fitsIn structs ty = true) os rvals →
      List.Forall₂ (fun o v => ∀ n w, o = .imm n w → v = .int n w) os rvals →
      ∀ p ∈ rs.zip rvals, p.2.fitsIn structs p.1.2 = true
  | [], [], [], .nil, .nil, .nil, _, hp => nomatch hp
  | o :: _, d :: rs, v :: rvals, .cons ho h₁, .cons ht h₂, .cons hi h₃, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · cases o with
      | var x => exact ht x d.2 rfl (decl_of_lookup (by simpa [argOk] using ho))
      | imm n w => rw [hi n w rfl]; simpa [argOk] using ho
    · exact fits_zip h₁ h₂ h₃ p hp

theorem bindVals_of_fits {structs : List (String × List Ty)} {e : H.HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (hl : ds.length = vs.length) (hf : ∀ p ∈ ds.zip vs, p.2.fitsIn structs p.1.2 = true) :
    H.bindVals structs e ds vs = some (bindEnv e ds vs) := by
  unfold H.bindVals
  rw [if_pos]
  · rfl
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    exact ⟨hl, fun p hp => hf p hp⟩

theorem mapM_len {α β : Type} {f : α → Option β} : ∀ {l : List α} {vs : List β}, l.mapM f = some vs →
    l.length = vs.length
  | [], vs, h => by simp at h; subst h; rfl
  | a :: l, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs', hvs', h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    simp [mapM_len hvs']

/-- Entering the continuation from the copy of a returning block of the callee: the input's call binds its results
    to the returned values, and what each result stands for in the output has its value. -/
theorem Raw.OkW.contEnter (hok : R.OkW cx.structs f g Tf Tg) {B : Nat} (hB : B ∈ R.returns)
    (hBm : (runMap R.blks B).isSome = true) {blkB : HBlock} (hgb : g.block? B = some blkB) {os : List Operand}
    (hos : blkB.term = .base (.ret os)) {e' : H.HEnv} {rvals : List H.Val}
    (hm : os.mapM (fun o => H.evalOp e' (sigma g.params R.args R.vals o)) = some rvals)
    (ht : List.Forall₂ (fun o v => ∀ x ty, o = .var x → g.Decl x ty → v.fitsIn cx.structs ty = true) os rvals)
    {eC : H.HEnv} (hent : (HLang cx I).enter e' (some (nu R.blks B)) R.C = some eC) (epre : H.HEnv) :
    Keep (nextVal f) e' eC ∧ H.bindVals cx.structs epre R.rs rvals = some (bindEnv epre R.rs rvals) ∧
      ∀ r ∈ R.rsIds, ∀ v, H.evalOp eC (R.sub (.var r)) = some v → (bindEnv epre R.rs rvals)[r]? = some v := by
  obtain ⟨hnd, -⟩ := call_unique hok.hpf hok.mem hok.body
  rcases hok.cont with ⟨-, hret, -, -⟩ | ⟨-, hco⟩
  · rw [hret] at hB; cases hB
  have hres := hco.len
  have hlrv := mapM_len hm
  rcases hco.shape with ⟨Rt, blk, os₀, hrt, hcp, hgr, hrterm, hf₂, hres'⟩ |
      ⟨ps, rets, hps, hpn, hpsF, hrets, hcp⟩
  · -- one return
    rw [hrt, List.mem_singleton] at hB
    subst hB
    rw [hgr] at hgb; cases hgb
    rw [hrterm] at hos; cases hos
    have heC : eC = e' := by
      simp [Lang.enter, hSyn, Raw.C, hcp, bindVals_nil] at hent
      exact hent.symm
    subst heC
    have hlr : R.rs.length = rvals.length := (List.Forall₂.length_eq hf₂).symm.trans hlrv
    refine ⟨Keep.refl _ _, bindVals_of_fits hlr (fits_zip hf₂ ht (mapM_imm (fun _ _ => rfl) hm)), fun r hr v hv => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hio : i < os.length := by have := List.Forall₂.length_eq hf₂; omega
    have hsub : R.sub (.var (R.rs[i]).1) = sigma g.params R.args R.vals os[i] := by
      unfold Raw.sub
      rw [subst_var_res hnd hres.symm hi]
      simp only [hres', List.getElem_map]
    rw [hsub] at hv
    obtain ⟨w, hw, hfw⟩ := mapM_get hm hio
    rw [hfw] at hv
    cases hv
    rw [bindEnv_get_nodup hnd hlr hi, (List.getElem?_eq_some_iff.mp hw).2]
  · -- several returns: the continuation's phis
    have hpl : ps.length = R.rs.length := by rw [← hres, hps, List.length_map]
    -- the returning block `B` in the witness's list, with its operands
    have hfind : ∃ q ∈ rets, q.1 = B ∧ q.2 = os ∧ rets.find? (fun q => nu R.blks q.1 == nu R.blks B) = some q := by
      have hmapped : ∀ q ∈ rets, (runMap R.blks q.1).isSome = true := by
        intro q hq
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        have hjr : j < R.returns.length := by have := hrets.length_eq; omega
        have hfa := (List.forall₂_iff_get.mp hrets).2 j hjr hj
        simp only [List.get_eq_getElem] at hfa
        rw [hfa.1]
        exact hco.mapped _ (List.getElem_mem _)
      have hcongr : rets.find? (fun q => nu R.blks q.1 == nu R.blks B) = rets.find? (fun q => q.1 == B) := by
        apply List.find?_congr
        intro q hq
        by_cases h : q.1 = B
        · simp [h]
        · have : nu R.blks q.1 ≠ nu R.blks B := fun he => h (nu_inj hok.bfresh (hmapped q hq) hBm he)
          simp [h, this]
      rw [hcongr]
      have hex : ∃ q ∈ rets, q.1 == B := by
        obtain ⟨j, hj, hjB⟩ := List.getElem_of_mem hB
        have hjr : j < rets.length := by have := hrets.length_eq; omega
        have hfa := (List.forall₂_iff_get.mp hrets).2 j hj hjr
        simp only [List.get_eq_getElem] at hfa
        exact ⟨rets[j], List.getElem_mem _, by simp [hfa.1, hjB]⟩
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
      have hqm := List.mem_of_find?_eq_some hq
      have hqB : q.1 = B := by simpa using List.find?_some hq
      refine ⟨q, hqm, hqB, ?_, hq⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqm
      have hjr : j < R.returns.length := by have := hrets.length_eq; omega
      have hfa := (List.forall₂_iff_get.mp hrets).2 j hjr hj
      simp only [List.get_eq_getElem] at hfa
      obtain ⟨hq1, blk', hgb', hterm', -⟩ := hfa
      rw [← hq1, hqB, hgb] at hgb'
      cases hgb'
      rw [hos] at hterm'
      cases hterm'
      rfl
    obtain ⟨q, hqm, hqB, hqos, hq⟩ := hfind
    have hosl : os.length = R.rs.length := by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqm
      have hjr : j < R.returns.length := by have := hrets.length_eq; omega
      have hfa := (List.forall₂_iff_get.mp hrets).2 j hjr hj
      simp only [List.get_eq_getElem] at hfa
      obtain ⟨-, -, -, -, hl⟩ := hfa
      rw [← hqos]; exact hl
    unfold Lang.enter at hent
    simp only [hSyn, Raw.C] at hent
    obtain ⟨pvals, hpv, hbind⟩ := Option.bind_eq_some_iff.mp hent
    -- the dsts of the continuation's phis are the result phis
    have hzi : ∀ {α : Type} (l : List α) (n : Nat), (l.zipIdx n).map Prod.fst = l := by
      intro α l
      induction l with
      | nil => intro n; rfl
      | cons a l ih => intro n; simp [List.zipIdx_cons, ih]
    have hdsts : R.cphis.map (·.dst) = ps.reverse := by
      rw [hcp, List.map_reverse, List.map_map]
      congr 1
      refine (List.map_congr_left (g := fun x : ((Nat × Ty) × Nat) × Nat => x.1.2) (fun x _ => rfl)).trans ?_
      rw [show (fun x : ((Nat × Ty) × Nat) × Nat => x.1.2) = (fun y : (Nat × Ty) × Nat => y.2) ∘ Prod.fst from rfl,
        ← List.map_map, hzi, List.map_snd_zip (by omega)]
    have hnd' : (R.cphis.map (·.dst)).Nodup := by rw [hdsts]; exact List.nodup_reverse.mpr hpn
    -- each result's phi takes the returned operand's value
    have hphi : ∀ i (hi : i < R.rs.length), ∃ v, eC[ps[i]'(by omega)]? = some v ∧
        v.fitsIn cx.structs (R.rs[i]).2 = true ∧ rvals[i]? = some v := by
      intro i hi
      let φ : Phi := ⟨ps[i]'(by omega), (R.rs[i]).2, rets.map fun (q : Nat × List Operand) =>
        (sigma g.params R.args R.vals (q.2.getD i (.imm 0 0)), nu R.blks q.1)⟩
      have hmem : φ ∈ R.cphis := by
        rw [hcp, List.mem_reverse, List.mem_map]
        refine ⟨((R.rs[i], ps[i]'(by omega)), i), ?_, rfl⟩
        have hil : i < (R.rs.zip ps).length := by simp; omega
        have : ((R.rs.zip ps).zipIdx)[i]'(by simpa using hil) = ((R.rs.zip ps)[i], i) := by
          simp [List.getElem_zipIdx]
        rw [show ((R.rs[i], ps[i]'(by omega)), i) = ((R.rs.zip ps)[i], i) by simp [List.getElem_zip], ← this]
        exact List.getElem_mem _
      obtain ⟨v, hfv, hev, hfit⟩ := bind_phis hpv hnd' hbind φ hmem
      have hio : i < os.length := by omega
      obtain ⟨w, hw, hfw⟩ := mapM_get hm hio
      have hinc : Steps.inc φ (nu R.blks B) = some (sigma g.params R.args R.vals os[i]) := by
        unfold Steps.inc
        simp only [φ, List.find?_map]
        have hp : ((fun x : Operand × Nat => x.2 == nu R.blks B) ∘ fun q : Nat × List Operand =>
            (sigma g.params R.args R.vals (q.2.getD i (.imm 0 0)), nu R.blks q.1)) =
            fun q => nu R.blks q.1 == nu R.blks B := by funext x; rfl
        rw [hp, hq]
        simp only [Option.map_some, hqos]
        rw [List.getD_eq_getElem]
      simp only [Option.bind_eq_bind, Option.bind_some, hinc] at hfv
      rw [hfw] at hfv
      have hwv : w = v := Option.some.inj hfv
      subst hwv
      exact ⟨w, hev, hfit, hw⟩
    have hlr : R.rs.length = rvals.length := hosl.symm.trans hlrv
    refine ⟨?_, bindVals_of_fits hlr fun p hp => ?_, fun r hr v hv => ?_⟩
    · have hl := bindVals_length hbind
      obtain ⟨rfl, -⟩ := bindVals_any hbind e'
      refine Keep.bind (fun d hd => ?_) _
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
      have hφd : φ.dst ∈ ps := by
        have := List.mem_map_of_mem (f := (·.dst)) hφ
        rw [hdsts, List.mem_reverse] at this
        exact this
      exact hpsF φ.dst hφd
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      simp only [List.getElem_zip]
      have hi' : i < R.rs.length := by simp at hi; omega
      obtain ⟨v, -, hfit, hv⟩ := hphi i hi'
      rw [(List.getElem?_eq_some_iff.mp hv).2]
      exact hfit
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have hsub : R.sub (.var (R.rs[i]).1) = .var (ps[i]'(by omega)) := by
        unfold Raw.sub
        rw [subst_var_res hnd hres.symm hi]
        simp only [hps, List.getElem_map]
      rw [hsub] at hv
      obtain ⟨w, hev, -, hw⟩ := hphi i hi
      have : v = w := by
        have h' : eC[ps[i]'(by omega)]? = some v := hv
        rw [hev] at h'; cases h'; rfl
      subst this
      rw [bindEnv_get_nodup hnd hlr hi, (List.getElem?_eq_some_iff.mp hw).2]

/-- What the input can do at the start of the call's block: enter it, run the statements before the call, evaluate the
    arguments and bind them to the callee's parameters; the block is reachable, and before the call the values in scope
    are bound and the stable results' entries hold. -/
structure AtCall (cx : H.Ctx) (I : Ethereum.ExecutionEnv) (P : String → Option HFunc) (f g : HFunc)
    (Tf : Steps.DomTree) (R : Raw) (s₀ s : (HLang cx I).BState) (epre : H.HEnv) (stpre : H.State)
    (vs : List H.Val) : Prop where
  reach : Reaches (ExecFunc (HLang cx I) P) f s₀ s
  id : s.2.2.1 = R.b.id
  enter : ∃ e₁, (HLang cx I).enter s.1 s.2.1 R.b = some e₁ ∧
    ExecBodyO (HLang cx I) (ExecFunc (HLang cx I) P) e₁ R.pre s.2.2.2 (.cont epre stpre)
  args : R.args.mapM (H.evalOp epre) = some vs
  params : H.bindVals cx.structs {} g.params vs = some (bindEnv {} g.params vs)
  reachB : (Tf.reach.find? R.b.id).isSome = true
  point : PointInvW f Tf cx.structs R.b.id R.pre.length epre
  entries : AliasGen.AliasPointW f Tf (R.stable (nextVal f)) R.b.id R.pre.length epre

/-- The continuation: the input runs the call's block, the callee's whole run as the call, as the output runs the
    continuation. -/
theorem contStep (hok : R.OkW cx.structs f g Tf Tg) (hgP : P R.n = some g)
    (hC : CallLe (Rel.eq (HLang cx I)) C' (ExecFunc (HLang cx I) P)) {s₀ s : (HLang cx I).BState}
    {epre : H.HEnv} {stpre : H.State} {vs : List H.Val} (hat : AtCall cx I P f g Tf R s₀ s epre stpre vs)
    {e₀g : HBlock} (he₀g : g.blocks.head? = some e₀g) {rvals : List H.Val} {e' : H.HEnv} {st' : H.State}
    (hg : ExecBlocksO (HLang cx I) (ExecFunc (HLang cx I) P) g (bindEnv {} g.params vs, none, e₀g.id, stpre)
      (.ret rvals st'))
    {B : Nat} (hBm : (runMap R.blks B).isSome = true) {blkB : HBlock} (hgb : g.block? B = some blkB)
    {os : List Operand} (hos : blkB.term = .base (.ret os)) (hB : B ∈ R.returns)
    (hm : os.mapM (fun o => H.evalOp e' (sigma g.params R.args R.vals o)) = some rvals)
    (ht : List.Forall₂ (fun o v => ∀ x ty, o = .var x → g.Decl x ty → v.fitsIn cx.structs ty = true) os rvals)
    (heq : OutEq f.ids R.rsIds e' epre)
    {n' : Next (HLang cx I)} (h : OneBlock (HLang cx I) C' (fraw f R) (e', some (nu R.blks B), R.c, st') n') :
    (∃ x, (HLang cx I).Excuse x ∧ OneBlock (HLang cx I) (ExecFunc (HLang cx I) P) f s (.done (.halt x))) ∨
    (∃ n, OneBlock (HLang cx I) (ExecFunc (HLang cx I) P) f s n ∧
      match n', n with
      | .next (e₂', p₂', d', st₂'), .next (e₂, p₂, d, st₂) => d' = d ∧ st₂' = st₂ ∧ p₂' = some R.c ∧
          p₂ = some R.b.id ∧ OutEnv f.ids R.rsIds (R.stable (nextVal f)) R.sub e₂' e₂ ∧ d ∈ R.b.term.succs ∧
          AliasGen.AliasBlkW f Tf (R.stable (nextVal f)) e₂ (some R.b.id)
      | .done o', .done o => o' = o
      | _, _ => False) := by
  have hs := hok.subOk
  have hCov := hok.located.covered hok.hpf
  have hlen := hok.len_b
  obtain ⟨hnd, -⟩ := call_unique hok.hpf hok.mem hok.body
  have hcs : R.b.body[R.pre.length]? = some ⟨R.rs, .base (.call R.n R.args)⟩ := by rw [hok.body]; simp
  obtain ⟨e₁, he₁, hpre⟩ := hat.enter
  have hbx := block_of_mem hok.hpf hok.mem
  obtain ⟨sb, pb, xb, stb⟩ := s
  have hxb : xb = R.b.id := hat.id
  subst hxb
  have hlook : hSyn.block? (fraw f R) R.c = some R.C := hok.block_cont
  have hpost : ∀ s ∈ R.post, StmtIn f.ids R.rsIds s := fun s hs' => hok.prePost s (List.mem_append_right _ hs')
  have hto := hok.termOps hok.mem
  -- the input's call: the callee's run
  have hcall : ExecFunc (HLang cx I) P R.n vs stpre (.ret rvals st') :=
    ExecFuncO.inline hgP ⟨e₀g, _, he₀g, hat.params, hg⟩
  have hin : ∀ {eC : H.HEnv}, (HLang cx I).enter e' (some (nu R.blks B)) R.C = some eC →
      H.bindVals cx.structs epre R.rs rvals = some (bindEnv epre R.rs rvals) ∧
        OutEnv f.ids R.rsIds (R.stable (nextVal f)) R.sub eC (bindEnv epre R.rs rvals) ∧
        AliasGen.AliasPointW f Tf (R.stable (nextVal f)) R.b.id (R.pre.length + 1) (bindEnv epre R.rs rvals) := by
    intro eC hent
    obtain ⟨hk, hbv, hres⟩ := hok.contEnter hB hBm hgb hos hm ht hent epre
    refine ⟨hbv, ⟨fun y hy hyr => ?_, fun r hr _ => hres r hr⟩, ?_⟩
    · have hyrs : y ∉ R.rs.map (·.1) := hyr
      rw [hk y (hok.ids_lt hy), bindEnv_other hyrs]
      exact heq y hy hyr
    -- the call completes the stable results' entries: the result is the value its stand-in has before the call
    refine AliasGen.alias_succ_idxW hok.hpf hok.located.mix hbx hat.reachB hcs hat.entries hbv fun v o hl j hj => ?_
    obtain ⟨hsub, hoid⟩ := hs.stable v o hl
    obtain ⟨w, hw⟩ : ∃ w, H.evalOp epre o = some w := by
      cases o with
      | imm n w => exact ⟨_, rfl⟩
      | var x =>
        obtain ⟨q, hqz, -, hq2, hfr⟩ := stable_mem hl
        obtain ⟨val, hval, -⟩ := hat.point x (hok.inScope hat.reachB q hqz hfr x hq2)
        exact ⟨val, hval⟩
    have hwC : H.evalOp eC o = some w := by
      rw [← hw]
      cases o with
      | imm => rfl
      | var x =>
        obtain ⟨hx, hxr⟩ := hoid x (by simp [Operand.ids])
        show eC[x]? = epre[x]?
        rw [hk x (hok.ids_lt hx)]
        exact heq x hx hxr
    have hbw := hres v (stable_key hl) w (by rw [hsub]; exact hwC)
    try dsimp only at hj
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hd
    have hg := bindEnv_get_nodup (e := epre) hnd (bindVals_length hbv) hjl
    rw [hg] at hbw
    refine ⟨w, ?_, hw⟩
    rw [List.getElem?_eq_some_iff]
    exact ⟨by have := bindVals_length hbv; omega, Option.some.inj hbw⟩
  have hrun : ∀ {o : (HLang cx I).BO}, H.bindVals cx.structs epre R.rs rvals = some (bindEnv epre R.rs rvals) →
      ExecBodyO (HLang cx I) (ExecFunc (HLang cx I) P) (bindEnv epre R.rs rvals) R.post st' o →
      ExecBodyO (HLang cx I) (ExecFunc (HLang cx I) P) e₁ R.b.body stb o := by
    intro o hbv ho
    show ExecBodyO (HLang cx I) (ExecFunc (HLang cx I) P) e₁ R.b.body stb o
    rw [hok.body]
    exact ExecBodyO.append hpre (.call (hSyn_call.mpr rfl) hat.args hcall hbv ho)
  cases h with
  | goto hb he' hbody hterm =>
    rw [hlook] at hb; cases hb
    obtain ⟨hbv, hr₁, hα₁⟩ := hin he'
    obtain ⟨o, ho, hres⟩ := hok.outRun hC hbx hat.reachB hok.post_get hpost hr₁ hα₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, -⟩ | ⟨e₂', e₂, st₂, ho', rfl, hr₂, hα₂⟩
    · exact .inl ⟨x, hx, .bodyHalt hbx he₁ (hrun hbv ho)⟩
    · cases hx
    · cases ho'
      rw [← hlen] at hα₂
      have ht' := outTerm hs hto hr₂ (AliasGen.term_agreeW hok.hpf hCov hbx hat.reachB hα₂) hterm
      obtain ⟨hgo, rfl⟩ := hTRes_goto ht'
      exact .inr ⟨_, .goto hbx he₁ (hrun hbv ho) ht', rfl, rfl, rfl, rfl, hr₂, stepTerm_goto hgo,
        AliasGen.alias_edgeW hbx hα₂⟩
  | ret hb he' hbody hterm =>
    rw [hlook] at hb; cases hb
    obtain ⟨hbv, hr₁, hα₁⟩ := hin he'
    obtain ⟨o, ho, hres⟩ := hok.outRun hC hbx hat.reachB hok.post_get hpost hr₁ hα₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, -⟩ | ⟨e₂', e₂, st₂, ho', rfl, hr₂, hα₂⟩
    · exact .inl ⟨x, hx, .bodyHalt hbx he₁ (hrun hbv ho)⟩
    · cases hx
    · cases ho'
      rw [← hlen] at hα₂
      exact .inr ⟨_, .ret hbx he₁ (hrun hbv ho)
        (outTerm hs hto hr₂ (AliasGen.term_agreeW hok.hpf hCov hbx hat.reachB hα₂) hterm), rfl⟩
  | halt hb he' hbody hterm =>
    rw [hlook] at hb; cases hb
    obtain ⟨hbv, hr₁, hα₁⟩ := hin he'
    obtain ⟨o, ho, hres⟩ := hok.outRun hC hbx hat.reachB hok.post_get hpost hr₁ hα₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, -⟩ | ⟨e₂', e₂, st₂, ho', rfl, hr₂, hα₂⟩
    · exact .inl ⟨x, hx, .bodyHalt hbx he₁ (hrun hbv ho)⟩
    · cases hx
    · cases ho'
      rw [← hlen] at hα₂
      exact .inr ⟨_, .halt hbx he₁ (hrun hbv ho)
        (outTerm hs hto hr₂ (AliasGen.term_agreeW hok.hpf hCov hbx hat.reachB hα₂) hterm), rfl⟩
  | bodyHalt hb he' hbody =>
    rw [hlook] at hb; cases hb
    obtain ⟨hbv, hr₁, hα₁⟩ := hin he'
    obtain ⟨o, ho, hres⟩ := hok.outRun hC hbx hat.reachB hok.post_get hpost hr₁ hα₁ hbody
    rcases hres with ⟨x, rfl, hx⟩ | ⟨x, hx, rfl⟩ | ⟨e₂', e₂, st₂, ho', -, -⟩
    · exact .inl ⟨x, hx, .bodyHalt hbx he₁ (hrun hbv ho)⟩
    · cases hx; exact .inr ⟨_, .bodyHalt hbx he₁ (hrun hbv ho), rfl⟩
    · cases ho'

/-! ## The simulation -/

theorem Reaches.run {c : H.Ctx} {I : Ethereum.ExecutionEnv} {C : CallRel (HLang c I)} {h : HFunc}
    {s₀ u : (HLang c I).BState} (hr : Reaches C h s₀ u) :
    ∀ {o : (HLang c I).FO}, ExecBlocksO (HLang c I) C h u o → ExecBlocksO (HLang c I) C h s₀ o := by
  induction hr with
  | start => exact fun h => h
  | step _ h₁ ih => exact fun h => ih (.next h₁ h)

/-- The output at a block of the caller other than the copies and the continuation, the input at the same block, where
    the stable results' entries hold at the end of the block it came from. -/
def QOut (cx : H.Ctx) (I : Ethereum.ExecutionEnv) (P : String → Option HFunc) (f : HFunc) (Tf : Steps.DomTree) (R : Raw)
    (s₀ s' s : (HLang cx I).BState) : Prop :=
  s'.2.2.1 = s.2.2.1 ∧ s'.2.2.2 = s.2.2.2 ∧ s.2.2.1 < nextBlock f ∧
    OutEnv f.ids R.rsIds (R.stable (nextVal f)) R.sub s'.1 s.1 ∧
    ((s'.2.1 = s.2.1 ∧ ∀ q, s.2.1 = some q → q ≠ R.c ∧ q ≠ R.b.id) ∨
      (s'.2.1 = some R.c ∧ s.2.1 = some R.b.id ∧ s.2.2.1 ∈ R.b.term.succs)) ∧
    Reaches (ExecFunc (HLang cx I) P) f s₀ s ∧ AliasGen.AliasBlkW f Tf (R.stable (nextVal f)) s.1 s.2.1

/-- The output in the copied region, the input at the start of the call's block, the callee alongside. -/
def QCopy (cx : H.Ctx) (I : Ethereum.ExecutionEnv) (P : String → Option HFunc) (f g : HFunc) (Tf : Steps.DomTree)
    (R : Raw) (s₀ s' s : (HLang cx I).BState) : Prop :=
  ∃ epre stpre vs e₀g B eg q, AtCall cx I P f g Tf R s₀ s epre stpre vs ∧ g.blocks.head? = some e₀g ∧
    (runMap R.blks B).isSome = true ∧ s'.2.2.1 = nu R.blks B ∧
    Reaches (ExecFunc (HLang cx I) P) g (bindEnv {} g.params vs, none, e₀g.id, stpre) (eg, q, B, s'.2.2.2) ∧
    CopyEnv g.params R.args R.vals eg s'.1 ∧ OutEq f.ids R.rsIds s'.1 epre ∧
    ((q = none ∧ s'.2.1 = some R.b.id ∧ B = e₀g.id) ∨
      ∃ q₀, q = some q₀ ∧ (runMap R.blks q₀).isSome = true ∧ s'.2.1 = some (nu R.blks q₀))

/-- The output at the continuation, the callee returned, the input at the start of the call's block. -/
def QCont (cx : H.Ctx) (I : Ethereum.ExecutionEnv) (P : String → Option HFunc) (f g : HFunc) (Tf : Steps.DomTree)
    (R : Raw) (s₀ s' s : (HLang cx I).BState) : Prop :=
  ∃ epre stpre vs e₀g B blkB os rvals, AtCall cx I P f g Tf R s₀ s epre stpre vs ∧ g.blocks.head? = some e₀g ∧
    ExecBlocksO (HLang cx I) (ExecFunc (HLang cx I) P) g (bindEnv {} g.params vs, none, e₀g.id, stpre)
      (.ret rvals s'.2.2.2) ∧
    s'.2.2.1 = R.c ∧ s'.2.1 = some (nu R.blks B) ∧ (runMap R.blks B).isSome = true ∧ g.block? B = some blkB ∧
    blkB.term = .base (.ret os) ∧ B ∈ R.returns ∧
    os.mapM (fun o => H.evalOp s'.1 (sigma g.params R.args R.vals o)) = some rvals ∧
    List.Forall₂ (fun o v => ∀ x ty, o = .var x → g.Decl x ty → v.fitsIn cx.structs ty = true) os rvals ∧
    OutEq f.ids R.rsIds s'.1 epre

theorem Raw.OkW.args_in (hok : R.OkW cx.structs f g Tf Tg) : ∀ a ∈ R.args, ∀ x ∈ a.ids, x ∈ f.ids := by
  have hin := HFunc.blockIn hok.mem
  have hcm : (⟨R.rs, .base (.call R.n R.args)⟩ : HStmt) ∈ R.b.body := by rw [hok.body]; simp
  intro a ha x hx
  exact hin.ops _ hcm a (by simp [HInst.ops, Inst.args, ha]) x hx

/-- The input at the call: the arguments evaluate, fit the callee's parameters, and read the same in the output. -/
theorem Raw.OkW.atCall (hok : R.OkW cx.structs f g Tf Tg) {s₀ s : (HLang cx I).BState} {env₀ : H.HEnv} {e₀ : HBlock}
    {args : List H.Val} {st₀ : H.State} (hs₀ : s₀ = (env₀, none, e₀.id, st₀)) (he₀ : f.blocks.head? = some e₀)
    (hp₀ : H.bindVals cx.structs {} f.params args = some env₀)
    (hreach : Reaches (ExecFunc (HLang cx I) P) f s₀ s) (hid : s.2.2.1 = R.b.id) {e₁ epre : H.HEnv}
    {stpre : H.State} (he₁ : (HLang cx I).enter s.1 s.2.1 R.b = some e₁)
    (hpre : ExecBodyO (HLang cx I) (ExecFunc (HLang cx I) P) e₁ R.pre s.2.2.2 (.cont epre stpre))
    (hα : AliasGen.AliasPointW f Tf (R.stable (nextVal f)) R.b.id R.pre.length epre) :
    ∃ vs, AtCall cx I P f g Tf R s₀ s epre stpre vs ∧
      ∀ e' : H.HEnv, OutEq f.ids R.rsIds e' epre → R.args.mapM (H.evalOp e') = some vs := by
  have hpf := hok.hpf
  have hbx := block_of_mem hpf hok.mem
  subst hs₀
  have hinv := reaches_invW hpf hreach (entry_invW hpf he₀ hp₀)
  rw [hid] at hinv
  have hpi₀ := point_zeroW (I := I) hpf hinv hbx he₁
  have hpi := prefix_invW hpf hbx hok.body hpre hpi₀
  have hs : R.b.body[R.pre.length]? = some ⟨R.rs, .base (.call R.n R.args)⟩ := by rw [hok.body]; simp
  have huse := stmt_usesW hpf hbx hinv.reach hs hpi
  have harg : ∀ a ∈ R.args, OperandOk f cx.structs epre a := fun a ha =>
    huse a (by simp [HInst.args, HInst.skel, Inst.args, ha])
  obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp (mapM_isSome_of fun a ha => by
    obtain ⟨v, hv, -⟩ := harg a ha; exact ⟨v, hv⟩)
  have hl : g.params.length = vs.length := hok.arity.trans (mapM_len hvs)
  refine ⟨vs, ⟨hreach, hid, ⟨e₁, he₁, hpre⟩, hvs, bindVals_of_fits hl fun pv hpv => ?_, hinv.reach, hpi, hα⟩,
    fun e' heq => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpv
    simp only [List.getElem_zip]
    have hia : i < R.args.length := by simp at hi; have := hok.arity; omega
    obtain ⟨v, hv, hfv⟩ := mapM_get hvs hia
    rw [(List.getElem?_eq_some_iff.mp hv).2]
    have hok' := hok.argOk (R.args[i], g.params[i]'(by simp at hi; omega)) (by
      have : (R.args.zip g.params)[i]'(by simp; have := hok.arity; simp at hi; omega) =
          (R.args[i], g.params[i]'(by simp at hi; omega)) := List.getElem_zip
      rw [← this]; exact List.getElem_mem _)
    simp only at hok'
    obtain ⟨w, hw, hfit⟩ := harg _ (List.getElem_mem hia)
    rw [hw] at hfv; cases hfv
    unfold Inline.argOk at hok'
    cases ha : R.args[i] with
    | var x =>
      rw [ha] at hok' hw
      exact hfit x _ ha (decl_of_lookup (by simpa using hok'))
    | imm bits n =>
      rw [ha] at hok' hw
      cases hw
      exact hok'
  · have hnr := args_not_results hpf hok.mem hok.body hinv.reach
    have hin := hok.args_in
    have hag := mapM_agree (H.evalOp e') (H.evalOp epre) id R.args (fun a ha => by
      cases a with
      | imm => rfl
      | var x =>
        have hx : x ∈ (Operand.var x).ids := by simp [Operand.ids]
        exact heq x (hin _ ha x hx) (hnr _ ha x hx))
    rw [List.map_id] at hag
    rw [hag]; exact hvs

/-- The input from the start of the call's block, the callee's run as its call: a halt of the callee is a halt of the
    call's block. -/
theorem callHaltBlock (hok : R.OkW cx.structs f g Tf Tg) (hgP : P R.n = some g) {s₀ s : (HLang cx I).BState}
    {epre : H.HEnv} {stpre : H.State} {vs : List H.Val} (hat : AtCall cx I P f g Tf R s₀ s epre stpre vs)
    {e₀g : HBlock} (he₀g : g.blocks.head? = some e₀g) {x : H.Outcome}
    (hg : ExecBlocksO (HLang cx I) (ExecFunc (HLang cx I) P) g (bindEnv {} g.params vs, none, e₀g.id, stpre)
      (.halt x)) :
    OneBlock (HLang cx I) (ExecFunc (HLang cx I) P) f s (.done (.halt x)) := by
  obtain ⟨e₁, he₁, hpre⟩ := hat.enter
  have hbx := block_of_mem hok.hpf hok.mem
  obtain ⟨sb, pb, xb, stb⟩ := s
  have hxb : xb = R.b.id := hat.id
  subst hxb
  have hcall : ExecFunc (HLang cx I) P R.n vs stpre (.halt x) := ExecFuncO.inline hgP ⟨e₀g, _, he₀g, hat.params, hg⟩
  refine .bodyHalt hbx he₁ ?_
  show ExecBodyO (HLang cx I) (ExecFunc (HLang cx I) P) e₁ R.b.body stb _
  rw [hok.body]
  exact ExecBodyO.append hpre (.callHalt (hSyn_call.mpr rfl) hat.args hcall)

/-- The simulation of the caller by the caller after a full site, before a never-returning callee's region is deleted. -/
theorem rawSim (hok : R.OkW cx.structs f g Tf Tg) (hgP : P R.n = some g)
    (hC : CallLe (Rel.eq (HLang cx I)) C' (ExecFunc (HLang cx I) P)) {env₀ : H.HEnv} {e₀ : HBlock}
    {args : List H.Val} {st₀ : H.State} (he₀ : f.blocks.head? = some e₀)
    (hp₀ : H.bindVals cx.structs {} f.params args = some env₀) :
    Sim (HLang cx I) C' (ExecFunc (HLang cx I) P) (fraw f R) f
      (fun s' s => QOut cx I P f Tf R (env₀, none, e₀.id, st₀) s' s ∨ QCopy cx I P f g Tf R (env₀, none, e₀.id, st₀) s' s ∨
        QCont cx I P f g Tf R (env₀, none, e₀.id, st₀) s' s) (fun o' o => o' = o) := by
  have hargs : ∀ a ∈ R.args, ∀ x ∈ a.ids, x < nextVal f := fun a ha x hx => hok.ids_lt (hok.args_in a ha x hx)
  intro s' s n' hQ h1
  rcases hQ with ⟨hx, hst, hlt, henv, hprev, hreach, ha⟩ | ⟨epre, stpre, vs, e₀g, B, eg, q, hat, he₀g, hBm, hy, hgr,
      hce, heq, hq⟩ | ⟨epre, stpre, vs, e₀g, B, blkB, os, rvals, hat, he₀g, hgrun, hyc, hyp, hBm, hgb, hos, hBr, hm,
      hty, heq⟩
  · -- outside the copied region
    obtain ⟨e', p', x', st'⟩ := s'
    obtain ⟨e, p, x, st⟩ := s
    simp only at hx hst hlt henv hprev
    subst hx hst
    have hinv : BlockInvW f Tf cx.structs e p x' := reaches_invW hok.hpf hreach (entry_invW hok.hpf he₀ hp₀)
    by_cases hxb : x' = R.b.id
    · subst hxb
      rcases callStep hok hC henv hinv ha hprev h1 with ⟨x, hx, hob⟩ | ⟨x, rfl, hob⟩ |
          ⟨e₂', e₁, epre, stpre, rfl, he₁, hpre, henv₂, hα⟩
      · exact .inl ⟨x, hx, .done hob⟩
      · exact .inr ⟨_, .done hob, rfl⟩
      · right
        obtain ⟨vs, hat, hargs'⟩ := hok.atCall (s := (e, p, R.b.id, st')) rfl he₀ hp₀ hreach rfl he₁ hpre hα
        obtain ⟨eg, heg, hE⟩ := hok.entry
        have hnuE : nu R.blks eg.id = R.E := by simp [nu, hE]
        refine ⟨_, Or.inr (Or.inl ⟨epre, stpre, vs, eg, eg.id, bindEnv {} g.params vs, none, hat, heg,
          by simp [hE], hnuE.symm, .start, CopyEnv.entry (hPre_params_nodup hok.hpg) hok.arity
            (hargs' e₂' henv₂.eq), henv₂.eq, .inl ⟨rfl, rfl, rfl⟩⟩), fun o h => h⟩
    · have hsome : (f.blocks.find? (·.id == x')).isSome = true := by
        have hb : ∃ blk, hSyn.block? (fraw f R) x' = some blk := by cases h1 <;> exact ⟨_, ‹_›⟩
        obtain ⟨blk, hb⟩ := hb
        rw [fraw_block, hok.block_out hlt] at hb
        cases hf : f.blocks.find? (·.id == x') with
        | none => rw [hf] at hb; cases hb
        | some _ => rfl
      obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp hsome
      have hBm := List.mem_of_find?_eq_some hB
      have hBid : B.id = x' := by simpa using List.find?_some hB
      subst hBid
      have hbx : f.block? B.id = some B := hB
      rcases outStep hok hC hBm hbx hxb henv hinv ha hprev h1 with ⟨x, hx, hob⟩ | ⟨n, hob, hn⟩
      · exact .inl ⟨x, hx, .done hob⟩
      · right
        cases n' with
        | next t' =>
          cases n with
          | done o => exact hn.elim
          | next t =>
            obtain ⟨e₂', p₂', d', st₂'⟩ := t'
            obtain ⟨e₂, p₂, d, st₂⟩ := t
            obtain ⟨h₁, h₂, h₃, h₄, hr₂, hd, ha₂⟩ := hn
            refine ⟨(e₂, p₂, d, st₂), Or.inl ⟨h₁, h₂, lt_nextBlock (succ_mem_blockLabels hBm hd), hr₂,
              .inl ⟨h₃.trans h₄.symm, fun q hq => ?_⟩, .step hreach hob, by rw [h₄]; exact ha₂⟩, fun o ho => .next hob ho⟩
            simp only at hq
            rw [h₄] at hq
            cases hq
            exact ⟨by have := hok.cfresh.1; have := hok.lt_of_mem hBm; omega, hxb⟩
        | done o' =>
          cases n with
          | next t => exact hn.elim
          | done o => exact ⟨o, .done hob, hn⟩
  · -- in the copied region
    obtain ⟨e', p', y, st'⟩ := s'
    simp only at hy hgr hce heq hq
    subst hy
    have hinv := reaches_invW hok.hpg hgr (entry_invW hok.hpg he₀g hat.params)
    have hq' : (q = none ∧ p' = some R.b.id ∧ ∃ e₀, g.blocks.head? = some e₀ ∧ B = e₀.id) ∨
        ∃ q₀, q = some q₀ ∧ (runMap R.blks q₀).isSome = true ∧ p' = some (nu R.blks q₀) := by
      rcases hq with ⟨h₁, h₂, h₃⟩ | h
      · exact .inl ⟨h₁, h₂, e₀g, he₀g, h₃⟩
      · exact .inr h
    rcases copyStep hok hC hargs hBm hinv hce hq' h1 with ⟨x, hx, hob⟩ | ⟨x, rfl, hob⟩ |
        ⟨e₂', eg₂, d, st₂, rfl, hob, hce₂, hk, hdm⟩ | ⟨e₂', st₂, blkB, os, rvals, rfl, hob, hgb, hos, hBr, hm, hty, hk⟩
    · exact .inl ⟨x, hx, .done (callHaltBlock hok hgP hat he₀g (Reaches.run hgr (.done hob)))⟩
    · exact .inr ⟨_, .done (callHaltBlock hok hgP hat he₀g (Reaches.run hgr (.done hob))), rfl⟩
    · refine .inr ⟨s, Or.inr (Or.inl ⟨epre, stpre, vs, e₀g, d, eg₂, some B, hat, he₀g, hdm, rfl, .step hgr hob, hce₂,
        fun y hy hyr => (hk y (hok.ids_lt hy)).trans (heq y hy hyr), .inr ⟨B, rfl, hBm, rfl⟩⟩), fun o h => h⟩
    · refine .inr ⟨s, Or.inr (Or.inr ⟨epre, stpre, vs, e₀g, B, blkB, os, rvals, hat, he₀g,
        Reaches.run hgr (.done hob), rfl, rfl, hBm, hgb, hos, hBr, hm, hty,
        fun y hy hyr => (hk y (hok.ids_lt hy)).trans (heq y hy hyr)⟩), fun o h => h⟩
  · -- at the continuation
    obtain ⟨e', p', y, st'⟩ := s'
    simp only at hgrun hyc hyp hm heq
    subst hyc hyp
    rcases contStep hok hgP hC hat he₀g hgrun hBm hgb hos hBr hm hty heq h1 with ⟨x, hx, hob⟩ | ⟨n, hob, hn⟩
    · exact .inl ⟨x, hx, .done hob⟩
    · right
      cases n' with
      | next t' =>
        cases n with
        | done o => exact hn.elim
        | next t =>
          obtain ⟨e₂', p₂', d', st₂'⟩ := t'
          obtain ⟨e₂, p₂, d, st₂⟩ := t
          obtain ⟨h₁, h₂, h₃, h₄, hr₂, hd, ha₂⟩ := hn
          exact ⟨(e₂, p₂, d, st₂), Or.inl ⟨h₁, h₂, lt_nextBlock (succ_mem_blockLabels hok.mem hd), hr₂,
            .inr ⟨h₃, h₄, hd⟩, .step hat.reach hob, by rw [h₄]; exact ha₂⟩, fun o ho => .next hob ho⟩
      | done o' =>
        cases n with
        | next t => exact hn.elim
        | done o => exact ⟨o, .done hob, hn⟩

/-- The caller after a full site, before a never-returning callee's region is deleted, refines the caller, its calls
    answered by the module `P` (whose function `R.n` is the callee), for any valid dominator trees `Tf`, `Tg`. -/
theorem raw_funcSimAtW (hok : R.OkW cx.structs f g Tf Tg) (hgP : P R.n = some g) :
    FuncSimAt (HLang cx I) (Rel.eq _) (ExecFunc (HLang cx I) P) (fraw f R) f := by
  intro C' hC ρ args' args st' st o' hargs hst h
  obtain rfl := Rel.eqWith_vals hargs
  obtain rfl : st' = st := hst
  obtain ⟨e', env, he'', hp, hr⟩ := h
  have he' : (fraw f R).blocks.head? = some e' := he''
  have hhead : (fraw f R).blocks.head? = (f.blocks.head?).map
      fun B => if B.id == R.b.id then R.fix R.b' else R.fix B := R.head_blocks f
  cases he₀ : f.blocks.head? with
  | none => rw [hhead, he₀] at he'; cases he'
  | some e₀ =>
    rw [hhead, he₀] at he'
    simp only [Option.map_some, Option.some.injEq] at he'
    have hid : hSyn.bid e' = e₀.id := by
      rw [← he']
      by_cases h : e₀.id = R.b.id
      · rw [if_pos (by simp [h])]; exact h.symm
      · rw [if_neg (by simp [h])]; rfl
    rw [hid] at hr
    have hinit : OutEnv f.ids R.rsIds (R.stable (nextVal f)) R.sub env env := by
      refine ⟨fun _ _ _ => rfl, fun r hr hl v hv => ?_⟩
      exfalso
      obtain ⟨z, hz, hzr⟩ := sub_fresh hl
      have hzp : z ∉ f.params.map (·.1) := by
        intro hzp
        obtain ⟨pp, hpp, hpz⟩ := List.mem_map.mp hzp
        rcases hzr with rfl | hzr
        · obtain ⟨-, hparr, -⟩ := call_unique hok.hpf hok.mem hok.body
          exact hparr pp hpp (by rw [hpz]; exact hr)
        · have := lt_nextVal (HFunc.param_mem hpp); omega
      obtain ⟨rfl, -⟩ := bindVals_any hp {}
      rw [hz] at hv
      have h0 : (bindEnv {} f.params args')[z]? = none := by rw [bindEnv_other hzp]; simp
      have h1 : (bindEnv {} f.params args')[z]? = some v := hv
      rw [h0] at h1
      cases h1
    obtain ⟨o, ho, hor⟩ := (rawSim hok hgP hC (st₀ := st') he₀ hp).run hr _
      (.inl ⟨rfl, rfl, hok.lt_of_mem (List.mem_of_mem_head? he₀), hinit, .inl ⟨rfl, fun q hq => nomatch hq⟩,
        .start, fun _ hp => nomatch hp⟩)
    refine ⟨o, ⟨e₀, env, he₀, hp, ho⟩, Rel.eqWith_ref.2 ?_⟩
    rcases hor with ⟨x, rfl, hx⟩ | rfl
    · exact .inl ⟨x, rfl, hx⟩
    · exact .inr rfl

/-- The caller after a full site, before a never-returning callee's region is deleted, refines the caller, its calls
    answered by the module `P` (whose function `R.n` is the callee). -/
theorem raw_funcSimAt (hok : R.Ok cx.structs f g) (hgP : P R.n = some g) :
    FuncSimAt (HLang cx I) (Rel.eq _) (ExecFunc (HLang cx I) P) (fraw f R) f :=
  raw_funcSimAtW hok.toW hgP

end step

end Fe.Sonatina.Stage3.Place.Inline
