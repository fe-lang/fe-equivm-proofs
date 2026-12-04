import Fe.Sonatina.Stage3.Steps.ObjLowerSim
import Fe.Sonatina.Stage3.Steps.ObjLowerCells
import Fe.Sonatina.Cfg.ObjFragFit

/-!
# Running the windows of the object lowering (`s3/enumtier`, step 3)

The simulation of one window of the input's statements by the output's, for `WinSim` and `FoldSim` of `ObjLowerSim`.
`StepSim` is the step relation of one output statement against one input statement (`ResRel`: the values related at the
declared types, the states by `StP`); `win_one` turns it into `WinRes` for the window of one input statement that the
output matches with one statement.  The per-window lemmas below prove `StepSim`; `win_one` is the glue.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-- The output's result of a step against the input's. -/
def ResRel (c' c : H.Ctx) (em : EnumMap) (les : List LoweredEnum) (ds : List (Nat × Ty)) :
    SRes H.Val H.State H.Outcome → SRes H.Val H.State H.Outcome → Prop
  | .ok vs' st', .ok vs st => (vs'.length = ds.length → VTs c' c em les ds vs' vs) ∧ StP st' st
  | .halt x', .halt x => x' = x
  | _, _ => False

/-- One step of the output from `(env', st')` is matched by the input's from `(env, st)`. -/
def StepSim (c' c : H.Ctx) (em : EnumMap) (les : List LoweredEnum) (I : ExecutionEnv) (env' env : HEnv)
    (st' st : H.State) (s s' : HStmt) : Prop :=
  ∀ r', HStep c' I env' st' s' r' →
    (∃ x, (HLang c I).Excuse x ∧ HStep c I env st s (.halt x)) ∨
      ∃ r, HStep c I env st s r ∧ ResRel c' c em les s.dsts r' r

theorem exec_cons_nocall {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}
    {env : (HLang c I).Env} {st : (HLang c I).St} {s : HStmt} {rest : List HStmt} {bo : (HLang c I).BO}
    (hnc : ∀ g as, s.inst ≠ .base (.call g as))
    (h : ExecBodyO (HLang c I) C env (s :: rest) st bo) :
    (∃ (vs : List H.Val) (st₁ : H.State) (env₁ : HEnv), HStep c I env st s (.ok vs st₁) ∧
        H.bindVals c.structs env s.dsts vs = some env₁ ∧ ExecBodyO (HLang c I) C env₁ rest st₁ bo) ∨
      ∃ x, HStep c I env st s (.halt x) ∧ bo = .halt x := by
  cases h with
  | step h hb hr => exact .inl ⟨_, _, _, h, hb, hr⟩
  | halt h => exact .inr ⟨_, h, rfl⟩
  | call hs => exact absurd (hSyn_call.mp hs) (hnc _ _)
  | callHalt hs => exact absurd (hSyn_call.mp hs) (hnc _ _)

/-- A step of a statement that is no `objStoreV` keeps the state free of out-of-range fragments. -/
theorem HStep.ff {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st st₁ : H.State} {s : HStmt} {vs : List H.Val}
    (hst : st.FragFit) (he : EnvFit env) (hv : ∀ ty o v, s.inst ≠ .objStoreV ty o v)
    (h : HStep c I env st s (.ok vs st₁)) : st₁.FragFit := by
  cases h with
  | ok hi => exact IRes.FF.of_ok (stepInst_ff c I env st hst he _ hv) hi
  | alloca => exact hst.alloc _ _ _ _
  | objAlloc => exact hst.allocObj _ _ _
  | malloc => exact (hst.alloc _ _ _ _).heapReq _

/-- A window of one input statement that the output matches with one statement, from the step relation. -/
theorem win_one {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {s s' : HStmt} {rest : List HStmt} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) (hnk : ¬ (s.inst.isAlias = true ∨ s.inst.isFresh = true))
    (htier : ∀ d ∈ s.dsts, tierTy c.structs tb.em tb.dead d.2 = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env') (hff : st'.FragFit)
    (hd : s'.dsts = s.dsts.map (lowerDst tb.em)) (hnc : ∀ g as, s'.inst ≠ .base (.call g as))
    (hnv : ∀ ty o v, s'.inst ≠ .objStoreV ty o v)
    (hrun : ExecBodyO (HLang c' I) C' env' (s' :: rest) st' bo)
    (hsim : StepSim c' c tb.em tb.les I env' env st' st s s') :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [s] rest env st bo := by
  have hP := T.G.hP
  have hU := hPre_declUnique hP
  rcases exec_cons_nocall hnc hrun with ⟨vs', st₁', env₁', hst', hbind', hrest⟩ | ⟨x, hst', rfl⟩
  · rcases hsim _ hst' with ⟨x, hx, hxs⟩ | ⟨r, hst, hrel⟩
    · exact .inl ⟨x, hx, fun post => ExecBodyO.halt hxs⟩
    · cases r with
      | halt x => simp [ResRel] at hrel
      | ok vs st₁ =>
        obtain ⟨hv, hS⟩ := hrel
        rw [hd] at hbind'
        have hl := (Cfg.AdceH.bindVals_iff.mp hbind').1
        rw [List.length_map] at hl
        obtain ⟨env₁, hbind, hE₁⟩ := EnvT.bind T.hT hU T.G.renOk hP hb hr hs hnk htier hE (hv hl.symm) hbind'
        exact .inr (.inr ⟨env₁', env₁, st₁, st₁', fun post o hex => ExecBodyO.step hst hbind hex, hE₁,
          bindVals_envFit hbind' hEF, hS, HStep.ff hff hEF hnv hst', hrest⟩)
  · rcases hsim _ hst' with ⟨x₁, hx, hxs⟩ | ⟨r, hst, hrel⟩
    · exact .inl ⟨x₁, hx, fun post => ExecBodyO.halt hxs⟩
    · cases r with
      | ok vs₂ st₂ => simp [ResRel] at hrel
      | halt x₂ =>
        have h2 : x = x₂ := hrel
        subst h2
        exact .inr (.inl ⟨x, rfl, fun post => ExecBodyO.halt hst⟩)

/-- The output's `alloca` against the input's `obj.alloc` of the same size. -/
theorem _root_.Fe.Sonatina.H.StP.allocObj {st' st : H.State} (h : StP st' st) (n a : Nat) (fresh : List UInt8) :
    StP (st'.alloc .alloca n a fresh) (st.allocObj n a fresh) := by
  refine ⟨h.world, h.heapReq, by simp [H.State.alloc, H.State.allocObj, h.size], ?_, h.pf.alloc _ _ _ _⟩
  intro b blk hb
  simp only [H.State.allocObj, Array.getElem?_push] at hb
  simp only [H.State.alloc, Array.getElem?_push]
  split at hb
  · rename_i hbs
    rw [h.size, if_pos hbs]
    cases hb
    refine ⟨_, rfl, rfl, rfl, rfl, by simp, fun i => Or.inr ?_⟩
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
    cases fresh[i]? <;> rfl
  · rename_i hbs
    rw [h.size, if_neg hbs]
    exact h.blocks b blk hb

/-- `obj.alloc` against `alloca` of the lowered type. -/
theorem stepSim_alloc {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {I : ExecutionEnv} {env' env : HEnv} {st' st : H.State}
    {v : Nat} {T : Ty} (hl : Ty.live c.structs em dead sizeFuel T = true)
    (hsz : (H.sizeOf c.structs sizeFuel T).isSome = true) (hS : StP st' st) :
    StepSim c' c em les I env' env st' st ⟨[(v, .objRef T)], .objAlloc T⟩
      ⟨[(v, .ptr (lowerTyE em T))], .base (.alloca (lowerTyE em T))⟩ := by
  intro r' h
  obtain ⟨n0, hn0⟩ := Option.isSome_iff_exists.mp hsz
  cases h with
  | ok hi => simp [H.stepInst] at hi
  | exit hi => simp [H.stepInst] at hi
  | ub hi => simp [H.stepInst] at hi
  | alloca hs hn ha hf =>
    injection hs with hs
    injection hs with hs
    subst hs
    have h1 := sizeOf_lowerTyE hT sizeFuel le_rfl T n0 hl hn0
    rw [h1] at hn
    obtain rfl := Option.some.inj hn
    refine .inr ⟨_, .objAlloc rfl hn0 ha hf, ?_⟩
    simp only [ResRel]
    exact ⟨fun _ => .cons (.objRef T (Or.inl (congrArg (H.Val.ptr · 0) hS.size))) .nil, hS.allocObj _ _ _⟩
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs

end Fe.Sonatina.Stage3.Place.ObjLower
