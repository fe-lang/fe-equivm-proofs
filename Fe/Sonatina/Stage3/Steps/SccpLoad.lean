import Fe.Sonatina.Stage3.Steps.FoldRules
import Fe.Sonatina.Stage3.Steps.GepFold
import Fe.Sonatina.Cfg.StaticRef

/-!
# The static `const.load`s of `sccp_fold` made `bitcast`s of their immediates (`s3/sccp`, R2)

Sonatina's `sccp` replaces a `const.load` of a static reference by the immediate the global holds there.  `AdceH` does not remove a
`const.load` (it may be stuck or `ub`, `AdceH.whyInst`), so the check of `sccp_fold` (`SccpAlias.checkFunc`) first rewrites each such
load whose value the output lacks to the `bitcast` of its immediate (`rewriteLoads`): a fold of an immediate, which the aliases (R1)
and the removal of the dead statements (`AdceH`) then take like any other.

**The rewrite** (`loadRw`): `v = const.load ty x` of `f`, `v` not defined in `f₂` and `x` a static reference of the table `refsOf`
(`FoldRules.inferRefs`, checked by `staticWfB`) whose load `FoldRules.foldLoad` reads as the immediate `imm w n`, becomes
`v = bitcast (imm w n) ty` when that `bitcast` folds to the immediate (`ImmFold.foldOf`: it gives the immediate's value, so `ty` is
`iw` and `n` fits it).

**Why it is a refinement** (`loadSim`: `FuncSim` at `Rel.eqSub`, the same environments and states).  The output's `bitcast` gives the
immediate's value and keeps the state (`ImmFold.hstep_fold`; it is never `ub`, `GepFold.stepInst_cast_cases`).  The input's
`const.load` gives the same (`FoldRules.hstep_constLoad`), as `x` is bound there, to its reference: an operand of a statement of a
reachable block is bound (`DefinedH.PointInv`, `stmt_uses`, for `f` in strict SSA form), and a static variable holds nothing or its
reference (`FoldRules.SRInv`: it holds once the parameters are bound, `srinv_params`, and is kept by a statement, `srinv_ok`,
`srinv_call`, and a block entry, `srinv_enter`).  Along a run: `BlockInv` and `SRInv` at each block state (`execBlocks_rw`), `PointInv` and `SRInv` at
each point of a block (`body_rw`).
-/

namespace Fe.Sonatina.Stage3.Place.SccpLoad

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.FoldRules (SEntry SRInv StaticWf foldLoad inferRefs staticWfB)
open Fe.Sonatina.Stage3.Place.ImmFold (foldOf hstep_fold)

/-! ## The rewrite -/

/-- `v = const.load ty x`, `v` not defined in `f₂` and `x` a static reference of `S` whose load `foldLoad` reads as the immediate
    `imm w n`: `v = bitcast (imm w n) ty`, if that `bitcast` folds to the immediate. -/
def loadRw (structs : List (String × List Ty)) (globals : List HGlobal) (S : List SEntry) (f₂ : HFunc) (s : HStmt) :
    Option HStmt :=
  match s.dsts, s.inst with
  | [(v, t)], .constLoad ty (.var x) =>
    match foldLoad structs globals S x ty with
    | some (.imm w n) =>
      let s' : HStmt := ⟨[(v, t)], .base (.cast .bitcast (.imm w n) ty)⟩
      if !f₂.ids.contains v && foldOf s' == some (v, w, n) then some s' else none
    | _ => none
  | _, _ => none

/-- The block with its static loads rewritten. -/
def rwBlock (structs : List (String × List Ty)) (globals : List HGlobal) (S : List SEntry) (f₂ : HFunc) (b : HBlock) : HBlock :=
  { b with body := b.body.map fun s => (loadRw structs globals S f₂ s).getD s }

/-- `f` with each static load whose value `f₂` lacks rewritten to the `bitcast` of its immediate. -/
def rewriteLoads (structs : List (String × List Ty)) (globals : List HGlobal) (f f₂ : HFunc) : HFunc :=
  { f with blocks := f.blocks.map (rwBlock structs globals (refsOf structs f) f₂) }

theorem loadRwPure_eq (structs : List (String × List Ty)) (globals : List HGlobal) (S : List SEntry) (f₂ : HFunc) (s : HStmt) :
    loadRwPure structs globals S f₂ s = loadRw structs globals S f₂ s := by
  rcases s with ⟨ds, i⟩
  unfold loadRwPure loadRwPureM loadRw
  cases ds with
  | nil => rfl
  | cons d ds' =>
    cases ds' with
    | cons _ _ => rfl
    | nil =>
      rcases d with ⟨v, t⟩
      cases i with
      | constLoad ty a =>
        cases a with
        | imm _ _ => rfl
        | var x =>
          dsimp only
          cases foldLoad structs globals S x ty with
          | none => rfl
          | some o =>
            cases o with
            | var _ => rfl
            | imm w n =>
              have hf : BranchPrune.foldOfPure ⟨[(v, t)], .base (.cast .bitcast (.imm w n) ty)⟩ =
                  ImmFold.foldOf ⟨[(v, t)], .base (.cast .bitcast (.imm w n) ty)⟩ := by
                cases ty <;> rfl
              have hid : inSet f₂.idSet v = f₂.ids.contains v := HFunc.in_idSet f₂ v
              dsimp only
              rw [hf, hid]
      | _ => rfl

theorem rewriteLoadsPure_eq (structs : List (String × List Ty)) (globals : List HGlobal) (f f₂ : HFunc) :
    rewriteLoadsPure structs globals f f₂ = rewriteLoads structs globals f f₂ := by
  unfold rewriteLoadsPure rewriteLoads
  dsimp only
  congr 1
  apply List.map_congr_left
  intro b _
  unfold rwBlockPureM rwBlock
  congr 1
  apply List.map_congr_left
  intro s _
  exact congrArg (·.getD s) (loadRwPure_eq structs globals (refsOf structs f) f₂ s)

/-- When `f` has no `const.load` statement, `rewriteLoads` leaves `f` unchanged. -/
theorem rewriteLoads_of_noConstLoad {structs : List (String × List Ty)} {globals : List HGlobal} {f f₂ : HFunc}
    (h : hasConstLoad f = false) : rewriteLoads structs globals f f₂ = f := by
  have hnb : ∀ b ∈ f.blocks, rwBlock structs globals (refsOf structs f) f₂ b = b := by
    intro b hbm
    have hns : ∀ s ∈ b.body, loadRw structs globals (refsOf structs f) f₂ s = none := by
      intro s hsm
      have hnc : (match s.inst with | .constLoad .. => true | _ => false) = false := by
        cases hc : (match s.inst with | .constLoad .. => true | _ => false)
        · rfl
        · have : hasConstLoad f = true := List.any_eq_true.mpr ⟨b, hbm, List.any_eq_true.mpr ⟨s, hsm, hc⟩⟩
          rw [this] at h; cases h
      cases s with | mk ds inst => cases inst <;> simp_all [loadRw]
    cases b with | mk bid phis body term =>
    simp only [rwBlock, HBlock.mk.injEq, true_and, and_true]
    have : body.map (fun s => (loadRw structs globals (refsOf structs f) f₂ s).getD s) = body.map id :=
      List.map_congr_left fun s hsm => by rw [hns s hsm]; rfl
    simpa using this
  cases f with | mk name params ret blocks =>
  simp only [rewriteLoads, HFunc.mk.injEq, true_and]
  have : blocks.map (rwBlock structs globals (refsOf structs ⟨name, params, ret, blocks⟩) f₂) = blocks.map id :=
    List.map_congr_left fun b hbm => hnb b hbm
  simpa using this

theorem loadRw_eq {structs : List (String × List Ty)} {globals : List HGlobal} {S : List SEntry} {f₂ : HFunc} {s s' : HStmt}
    (h : loadRw structs globals S f₂ s = some s') :
    ∃ v t ty x w n, s = ⟨[(v, t)], .constLoad ty (.var x)⟩ ∧ s' = ⟨[(v, t)], .base (.cast .bitcast (.imm w n) ty)⟩ ∧
      foldLoad structs globals S x ty = some (.imm w n) ∧ foldOf s' = some (v, w, n) := by
  rcases s with ⟨ds, i⟩
  unfold loadRw at h
  split at h
  · next v t ty x hd hi =>
    simp only at hd hi
    subst hd hi
    split at h
    · next w n hfl =>
      simp only at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨v, t, ty, x, w, n, rfl, rfl, hfl, hc.2⟩
      · cases h
    · cases h
  · cases h

/-! ## The run -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f f₂ : HFunc}

/-- The statements of a block of `f` with the static loads rewritten run as the originals, from a point where `PointInv` and `SRInv`
    hold, and both hold at the end. -/
theorem body_rw {C : CallRel (HLang c I)} (hP : hPre f = true) {S : List SEntry} (hW : StaticWf f c.structs S) {b : Nat}
    {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e : HEnv} {st : H.State} {o : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → PointInv f c.structs b k e → SRInv S e →
      ExecBodyO (HLang c I) C e (l.map fun s => (loadRw c.structs c.globals S f₂ s).getD s) st o →
      ExecBodyO (HLang c I) C e l st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ → PointInv f c.structs b (k + l.length) e₂ ∧ SRInv S e₂
  | [], k, post, e, st, o, hd, hpi, hsr, h => by
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.nil, fun e₂ st₂ h' => by
      obtain ⟨rfl, rfl⟩ := BOut.cont.inj h'
      simpa using ⟨hpi, hsr⟩⟩
  | s :: rest, k, post, e, st, o, hd, hpi, hsr, h => by
    simp only [List.map_cons] at h
    have hsk : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest ++ post := by
      rw [← List.drop_drop, hd]; rfl
    have hbm := List.mem_of_find?_eq_some hb
    have hsm := List.mem_of_getElem? hsk
    -- the rest of the block, after the statement bound its results
    have hnext : ∀ {vs : List H.Val} {e₁ : HEnv} {st₁ : H.State}, H.bindVals c.structs e s.dsts vs = some e₁ → SRInv S e₁ →
        ExecBodyO (HLang c I) C e₁ (rest.map fun s => (loadRw c.structs c.globals S f₂ s).getD s) st₁ o →
        ExecBodyO (HLang c I) C e₁ rest st₁ o ∧
          ∀ e₂ st₂, o = .cont e₂ st₂ → PointInv f c.structs b (k + (s :: rest).length) e₂ ∧ SRInv S e₂ := by
      intro vs e₁ st₁ hbv hsr₁ hrr
      obtain ⟨hr', hend⟩ := body_rw hP hW hb hr rest hd' (point_succ hP hb hsk hpi hbv) hsr₁ hrr
      refine ⟨hr', fun e₂ st₂ h' => ?_⟩
      have := hend e₂ st₂ h'
      rwa [show k + 1 + rest.length = k + (s :: rest).length by simp; omega] at this
    cases hrw : loadRw c.structs c.globals S f₂ s with
    | none =>
      simp only [hrw, Option.getD_none] at h
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
          ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
      · obtain ⟨hr', hend⟩ := hnext hbv (FoldRules.srinv_ok rfl hW hbm hsm hsr hs hbv) hrr
        exact ⟨.step hs hbv hr', hend⟩
      · exact ⟨.halt hs, fun _ _ h' => by cases h'⟩
      · obtain ⟨hr', hend⟩ := hnext hbv (FoldRules.srinv_call hW hbm hsm hsr hi hbv) hrr
        exact ⟨.call (hSyn_call.mpr hi) ha hc hbv hr', hend⟩
      · exact ⟨.callHalt (hSyn_call.mpr hi) ha hc, fun _ _ h' => by cases h'⟩
    | some s' =>
      simp only [hrw, Option.getD_some] at h
      obtain ⟨v, t, ty, x, w, n, rfl, rfl, hfl, hfo⟩ := loadRw_eq hrw
      -- `x`, an operand of the statement, is bound: the `const.load` gives the immediate
      obtain ⟨xv, hxv, -⟩ := stmt_uses hP hb hr hsk hpi (.var x) (by simp [HInst.args, HInst.skel, Inst.args])
      obtain ⟨w', hw', hew⟩ := FoldRules.hstep_constLoad rfl rfl hsr hxv hfl [(v, t)] st
      obtain rfl : w' = .int w n := (Option.some.inj hew).symm
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨y, hs, rfl⟩ |
          ⟨g, as, vs, rs, st₁, e₁, hi, -⟩ | ⟨g, as, vs, y, hi, -⟩
      · obtain ⟨rfl, rfl⟩ := hstep_fold hs hfo
        obtain ⟨hr', hend⟩ := hnext hbv (FoldRules.srinv_ok rfl hW hbm hsm hsr hw' hbv) hrr
        exact ⟨.step hw' hbv hr', hend⟩
      · exfalso
        cases hs with
        | exit hi =>
          rcases GepFold.stepInst_cast_cases (c := c) (I := I) e st .bitcast (.imm w n) ty with ⟨vs, st₁, h1⟩ | h1
          · rw [h1] at hi; cases hi
          · rw [hi] at h1; simp [stuckI] at h1
        | ub hi =>
          rcases GepFold.stepInst_cast_cases (c := c) (I := I) e st .bitcast (.imm w n) ty with ⟨vs, st₁, h1⟩ | h1
          · rw [h1] at hi; cases hi
          · rw [hi] at h1; simp [stuckI] at h1
        | exhausted hs' => cases hs'
      · cases hi
      · cases hi

/-- A block of the output is the block of `f` of that id, its static loads rewritten. -/
theorem block_rewriteLoads {structs : List (String × List Ty)} {globals : List HGlobal} {id : Nat} {b' : HBlock}
    (h : hSyn.block? (rewriteLoads structs globals f f₂) id = some b') :
    ∃ b, hSyn.block? f id = some b ∧ b' = rwBlock structs globals (refsOf structs f) f₂ b := by
  simp only [Syn.block?, hSyn, rewriteLoads] at h ⊢
  rw [List.find?_map] at h
  cases hf : f.blocks.find? (fun b => b.id == id) with
  | none => simp [Function.comp_def, rwBlock, hf] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    simp only [Function.comp_def, rwBlock, hf, Option.map_some, Option.some.injEq] at h
    exact h.symm

/-- One block of the output is the block of `f`, from a block state where `BlockInv` and `SRInv` hold; `SRInv` holds at the next. -/
theorem oneBlock_rw {C : CallRel (HLang c I)} (hP : hPre f = true) {s : (HLang c I).BState} {n : Next (HLang c I)}
    (hbi : BlockInv f c.structs s.1 s.2.1 s.2.2.1) (hsr : SRInv (refsOf c.structs f) s.1)
    (h : OneBlock (HLang c I) C (rewriteLoads c.structs c.globals f f₂) s n) :
    OneBlock (HLang c I) C f s n ∧ ∀ t, n = .next t → SRInv (refsOf c.structs f) t.1 := by
  obtain ⟨env, prev, id, st⟩ := s
  have hW := refsOf_wf c.structs f
  -- the part the four cases share
  have core : ∀ {b' : HBlock} {env₁ : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? (rewriteLoads c.structs c.globals f f₂) id = some b' → (HLang c I).enter env prev b' = some env₁ →
      ExecBodyO (HLang c I) C env₁ b'.body st o →
      ∃ b, f.block? id = some b ∧ b' = rwBlock c.structs c.globals (refsOf c.structs f) f₂ b ∧
        ExecBodyO (HLang c I) C env₁ b.body st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ → SRInv (refsOf c.structs f) e₂ := by
    intro b' env₁ o hb he hbody
    obtain ⟨b, hb₀, rfl⟩ := block_rewriteLoads hb
    have hb₀' : f.block? id = some b := hb₀
    obtain ⟨hbody', hend⟩ := body_rw hP hW hb₀' hbi.reach b.body (k := 0) (post := []) (by simp) (point_zero hP hbi hb₀' he)
      (FoldRules.srinv_enter hW (List.mem_of_find?_eq_some hb₀') hsr ((enter_eq c I env prev b).trans he)) hbody
    exact ⟨b, hb₀', rfl, hbody', fun e₂ st₂ h => (hend e₂ st₂ h).2⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, hbody₀, hend⟩ := core hb he hbody
    exact ⟨.goto hb₀ he hbody₀ ht, fun t ht' => by cases ht'; exact hend _ _ rfl⟩
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, hbody₀, -⟩ := core hb he hbody
    exact ⟨.ret hb₀ he hbody₀ ht, fun t ht' => by cases ht'⟩
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, hbody₀, -⟩ := core hb he hbody
    exact ⟨.halt hb₀ he hbody₀ ht, fun t ht' => by cases ht'⟩
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, rfl, hbody₀, -⟩ := core hb he hbody
    exact ⟨.bodyHalt hb₀ he hbody₀, fun t ht' => by cases ht'⟩

theorem execBlocks_rw {C : CallRel (HLang c I)} (hP : hPre f = true) {s : (HLang c I).BState} {o : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C (rewriteLoads c.structs c.globals f f₂) s o) :
    BlockInv f c.structs s.1 s.2.1 s.2.2.1 → SRInv (refsOf c.structs f) s.1 → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hbi hsr
    obtain ⟨h₁', hnext⟩ := oneBlock_rw hP hbi hsr h₁
    exact .next h₁' (ih (oneBlock_inv hP hbi h₁') (hnext _ rfl))
  | done h₁ =>
    intro hbi hsr
    exact .done (oneBlock_rw hP hbi hsr h₁).1

/-- The static loads rewritten: the same behaviour, for any calls. -/
theorem loadSim (hP : hPre f = true) (f₂ : HFunc) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (rewriteLoads c.structs c.globals f f₂) f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) (rewriteLoads c.structs c.globals f f₂) C C' hC ρ args'
    args st' st o' ha hs h
  have he' : (f.blocks.map (rwBlock c.structs c.globals (refsOf c.structs f) f₂)).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e = rwBlock c.structs c.globals (refsOf c.structs f) f₂ b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  have hp' : H.bindVals c.structs {} f.params args = some env := hp
  exact ⟨og, ⟨b, env, hb, hp, execBlocks_rw hP hr (entry_inv hP hb hp')
    (FoldRules.srinv_params (refsOf_wf c.structs f) hp')⟩, hog⟩

/-- Witness-parameterized `body_rw`. -/
theorem body_rwW {C : CallRel (HLang c I)} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {S : List SEntry} (hW : StaticWf f c.structs S) {b : Nat}
    {blk : HBlock} (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e : HEnv} {st : H.State} {o : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → PointInvW f TD c.structs b k e → SRInv S e →
      ExecBodyO (HLang c I) C e (l.map fun s => (loadRw c.structs c.globals S f₂ s).getD s) st o →
      ExecBodyO (HLang c I) C e l st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ → PointInvW f TD c.structs b (k + l.length) e₂ ∧ SRInv S e₂
  | [], k, post, e, st, o, hd, hpi, hsr, h => by
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.nil, fun e₂ st₂ h' => by
      obtain ⟨rfl, rfl⟩ := BOut.cont.inj h'
      simpa using ⟨hpi, hsr⟩⟩
  | s :: rest, k, post, e, st, o, hd, hpi, hsr, h => by
    simp only [List.map_cons] at h
    have hsk : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest ++ post := by
      rw [← List.drop_drop, hd]; rfl
    have hbm := List.mem_of_find?_eq_some hb
    have hsm := List.mem_of_getElem? hsk
    have hnext : ∀ {vs : List H.Val} {e₁ : HEnv} {st₁ : H.State}, H.bindVals c.structs e s.dsts vs = some e₁ → SRInv S e₁ →
        ExecBodyO (HLang c I) C e₁ (rest.map fun s => (loadRw c.structs c.globals S f₂ s).getD s) st₁ o →
        ExecBodyO (HLang c I) C e₁ rest st₁ o ∧
          ∀ e₂ st₂, o = .cont e₂ st₂ → PointInvW f TD c.structs b (k + (s :: rest).length) e₂ ∧ SRInv S e₂ := by
      intro vs e₁ st₁ hbv hsr₁ hrr
      obtain ⟨hr', hend⟩ := body_rwW hP hW hb hr rest hd' (point_succW hP hb hsk hpi hbv) hsr₁ hrr
      refine ⟨hr', fun e₂ st₂ h' => ?_⟩
      have := hend e₂ st₂ h'
      rwa [show k + 1 + rest.length = k + (s :: rest).length by simp; omega] at this
    cases hrw : loadRw c.structs c.globals S f₂ s with
    | none =>
      simp only [hrw, Option.getD_none] at h
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
          ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
      · obtain ⟨hr', hend⟩ := hnext hbv (FoldRules.srinv_ok rfl hW hbm hsm hsr hs hbv) hrr
        exact ⟨.step hs hbv hr', hend⟩
      · exact ⟨.halt hs, fun _ _ h' => by cases h'⟩
      · obtain ⟨hr', hend⟩ := hnext hbv (FoldRules.srinv_call hW hbm hsm hsr hi hbv) hrr
        exact ⟨.call (hSyn_call.mpr hi) ha hc hbv hr', hend⟩
      · exact ⟨.callHalt (hSyn_call.mpr hi) ha hc, fun _ _ h' => by cases h'⟩
    | some s' =>
      simp only [hrw, Option.getD_some] at h
      obtain ⟨v, t, ty, x, w, n, rfl, rfl, hfl, hfo⟩ := loadRw_eq hrw
      obtain ⟨xv, hxv, -⟩ := stmt_usesW hP hb hr hsk hpi (.var x) (by simp [HInst.args, HInst.skel, Inst.args])
      obtain ⟨w', hw', hew⟩ := FoldRules.hstep_constLoad rfl rfl hsr hxv hfl [(v, t)] st
      obtain rfl : w' = .int w n := (Option.some.inj hew).symm
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨y, hs, rfl⟩ |
          ⟨g, as, vs, rs, st₁, e₁, hi, -⟩ | ⟨g, as, vs, y, hi, -⟩
      · obtain ⟨rfl, rfl⟩ := hstep_fold hs hfo
        obtain ⟨hr', hend⟩ := hnext hbv (FoldRules.srinv_ok rfl hW hbm hsm hsr hw' hbv) hrr
        exact ⟨.step hw' hbv hr', hend⟩
      · exfalso
        cases hs with
        | exit hi =>
          rcases GepFold.stepInst_cast_cases (c := c) (I := I) e st .bitcast (.imm w n) ty with ⟨vs, st₁, h1⟩ | h1
          · rw [h1] at hi; cases hi
          · rw [hi] at h1; simp [stuckI] at h1
        | ub hi =>
          rcases GepFold.stepInst_cast_cases (c := c) (I := I) e st .bitcast (.imm w n) ty with ⟨vs, st₁, h1⟩ | h1
          · rw [h1] at hi; cases hi
          · rw [hi] at h1; simp [stuckI] at h1
        | exhausted hs' => cases hs'
      · cases hi
      · cases hi

/-- Witness-parameterized `oneBlock_rw`. -/
theorem oneBlock_rwW {C : CallRel (HLang c I)} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {s : (HLang c I).BState} {n : Next (HLang c I)}
    (hbi : BlockInvW f TD c.structs s.1 s.2.1 s.2.2.1) (hsr : SRInv (refsOf c.structs f) s.1)
    (h : OneBlock (HLang c I) C (rewriteLoads c.structs c.globals f f₂) s n) :
    OneBlock (HLang c I) C f s n ∧ ∀ t, n = .next t → SRInv (refsOf c.structs f) t.1 := by
  obtain ⟨env, prev, id, st⟩ := s
  have hW := refsOf_wf c.structs f
  have core : ∀ {b' : HBlock} {env₁ : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? (rewriteLoads c.structs c.globals f f₂) id = some b' → (HLang c I).enter env prev b' = some env₁ →
      ExecBodyO (HLang c I) C env₁ b'.body st o →
      ∃ b, f.block? id = some b ∧ b' = rwBlock c.structs c.globals (refsOf c.structs f) f₂ b ∧
        ExecBodyO (HLang c I) C env₁ b.body st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ → SRInv (refsOf c.structs f) e₂ := by
    intro b' env₁ o hb he hbody
    obtain ⟨b, hb₀, rfl⟩ := block_rewriteLoads hb
    have hb₀' : f.block? id = some b := hb₀
    obtain ⟨hbody', hend⟩ := body_rwW hP hW hb₀' hbi.reach b.body (k := 0) (post := []) (by simp) (point_zeroW hP hbi hb₀' he)
      (FoldRules.srinv_enter hW (List.mem_of_find?_eq_some hb₀') hsr ((enter_eq c I env prev b).trans he)) hbody
    exact ⟨b, hb₀', rfl, hbody', fun e₂ st₂ h => (hend e₂ st₂ h).2⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, hbody₀, hend⟩ := core hb he hbody
    exact ⟨.goto hb₀ he hbody₀ ht, fun t ht' => by cases ht'; exact hend _ _ rfl⟩
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, hbody₀, -⟩ := core hb he hbody
    exact ⟨.ret hb₀ he hbody₀ ht, fun t ht' => by cases ht'⟩
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, hbody₀, -⟩ := core hb he hbody
    exact ⟨.halt hb₀ he hbody₀ ht, fun t ht' => by cases ht'⟩
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, rfl, hbody₀, -⟩ := core hb he hbody
    exact ⟨.bodyHalt hb₀ he hbody₀, fun t ht' => by cases ht'⟩

/-- Witness-parameterized `execBlocks_rw`. -/
theorem execBlocks_rwW {C : CallRel (HLang c I)} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {s : (HLang c I).BState} {o : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C (rewriteLoads c.structs c.globals f f₂) s o) :
    BlockInvW f TD c.structs s.1 s.2.1 s.2.2.1 → SRInv (refsOf c.structs f) s.1 → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hbi hsr
    obtain ⟨h₁', hnext⟩ := oneBlock_rwW hP hbi hsr h₁
    exact .next h₁' (ih (oneBlock_invW hP hbi h₁') (hnext _ rfl))
  | done h₁ =>
    intro hbi hsr
    exact .done (oneBlock_rwW hP hbi hsr h₁).1

/-- Witness-parameterized `loadSim`. -/
theorem loadSimW {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true) (f₂ : HFunc) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (rewriteLoads c.structs c.globals f f₂) f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) (rewriteLoads c.structs c.globals f f₂) C C' hC ρ args'
    args st' st o' ha hs h
  have he' : (f.blocks.map (rwBlock c.structs c.globals (refsOf c.structs f) f₂)).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e = rwBlock c.structs c.globals (refsOf c.structs f) f₂ b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  have hp' : H.bindVals c.structs {} f.params args = some env := hp
  exact ⟨og, ⟨b, env, hb, hp, execBlocks_rwW hP hr (entry_invW hP hb hp')
    (FoldRules.srinv_params (refsOf_wf c.structs f) hp')⟩, hog⟩

end sim

end Fe.Sonatina.Stage3.Place.SccpLoad
