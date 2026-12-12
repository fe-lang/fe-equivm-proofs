import Fe.Sonatina.Cfg.HopCheck
import Fe.Sonatina.Cfg.HopRel

/-!
# The simulation of a block duplication (`s4/passes/DESIGN-CFG.md` §3, tip T3)

`checkFunc_sound`: a pair `Cfg.Hop.checkFunc kb` accepts, with a sound knowledge `kb` (`KbOk`), is a `FuncSim` of the input by the
output at `Rel.eqSub`.  The relation of block states (`Q`) relates the output entering a live block `b'` of the witness, a
block state of the output's run from its entry (`OutReach`), to the input entering the block `b'` stands for: the same state,
the input's run a run of `f` (`DefinedH.BlockInv`), and the entry property: if the output enters `b'`, the input enters its
block, and the witness's images at `b'` relate the two environments (`ImgRel`).  A knowledge may use the output's run up to
the end of the block (`KbOk`): the function, the block, the run that reached it and its statements.  One output block is matched by the input's block, the hops it runs after it, and the target's entry:

- the statements both run (`walkSame`), each the input's with operands among the images (`hstep_img`); a call by `CallLe`;
- the copies (`poolOk`): the output alone runs them; each gives values in the same state (`pure_of_pureCopy`), each name is
  defined once and no copy reads a name a later one defines, so at the end of the block each copy's equation holds
  (`CopyOk`);
- the hops: the input alone runs them; each phi takes its entry's value (bound and typed by `hPre f` and `phisTyped`), each
  statement computes what a copy computed (`hopBody_sim`), each branch goes where the knowledge decides (`decideTerm_sound`);
- the terminator: the output's slot is the input's (`termSlots`), and its target's entry gives the witness's images
  (`edgeOk`).
-/

namespace Fe.Sonatina.Cfg.Hop

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (NatMap)

/-! ## Runs of statements -/

section body

variable {L : Lang hSyn} {C : CallRel L}

/-- A run of two lists of statements splits at the end of the first. -/
theorem ExecBodyO.split : ∀ {l₁ l₂ : List HStmt} {env : L.Env} {st : L.St} {b : L.BO},
    ExecBodyO L C env (l₁ ++ l₂) st b →
      (∃ x, b = .halt x ∧ ExecBodyO L C env l₁ st (.halt x)) ∨
      ∃ env₁ st₁, ExecBodyO L C env l₁ st (.cont env₁ st₁) ∧ ExecBodyO L C env₁ l₂ st₁ b
  | [], _, _, _, _, h => .inr ⟨_, _, .nil, h⟩
  | s :: l₁, l₂, env, st, b, h => by
    cases h with
    | step hs hb hr =>
      rcases ExecBodyO.split hr with ⟨x, rfl, hx⟩ | ⟨e₁, s₁, h₁, h₂⟩
      · exact .inl ⟨x, rfl, .step hs hb hx⟩
      · exact .inr ⟨e₁, s₁, .step hs hb h₁, h₂⟩
    | halt hs => exact .inl ⟨_, rfl, .halt hs⟩
    | call hs ha hc hb hr =>
      rcases ExecBodyO.split hr with ⟨x, rfl, hx⟩ | ⟨e₁, s₁, h₁, h₂⟩
      · exact .inl ⟨x, rfl, .call hs ha hc hb hx⟩
      · exact .inr ⟨e₁, s₁, .call hs ha hc hb h₁, h₂⟩
    | callHalt hs ha hc => exact .inl ⟨_, rfl, .callHalt hs ha hc⟩

/-- A run of two lists of statements, the first ending normally. -/
theorem ExecBodyO.append : ∀ {l₁ l₂ : List HStmt} {env env₁ : L.Env} {st st₁ : L.St} {b : L.BO},
    ExecBodyO L C env l₁ st (.cont env₁ st₁) → ExecBodyO L C env₁ l₂ st₁ b → ExecBodyO L C env (l₁ ++ l₂) st b
  | [], _, _, _, _, _, _, h₁, h₂ => by cases h₁; exact h₂
  | _ :: _, _, _, _, _, _, _, h₁, h₂ => by
    cases h₁ with
    | step hs hb hr => exact .step hs hb (ExecBodyO.append hr h₂)
    | call hs ha hc hb hr => exact .call hs ha hc hb (ExecBodyO.append hr h₂)

/-- A run of statements that halts in the first list halts. -/
theorem ExecBodyO.append_halt : ∀ {l₁ l₂ : List HStmt} {env : L.Env} {st : L.St} {x : L.H},
    ExecBodyO L C env l₁ st (.halt x) → ExecBodyO L C env (l₁ ++ l₂) st (.halt x)
  | [], _, _, _, _, h => by cases h
  | _ :: _, _, _, _, _, h => by
    cases h with
    | step hs hb hr => exact .step hs hb (ExecBodyO.append_halt hr)
    | halt hs => exact .halt hs
    | call hs ha hc hb hr => exact .call hs ha hc hb (ExecBodyO.append_halt hr)
    | callHalt hs ha hc => exact .callHalt hs ha hc

end body

/-! ## Bindings -/

theorem foldl_insert_keys {β : Type} :
    ∀ (l : List (Nat × β)) (e₁ e₂ : Std.TreeMap Nat β) (k : Nat), k ∈ l.map (·.1) →
      (l.foldl (fun e p => e.insert p.1 p.2) e₁)[k]? = (l.foldl (fun e p => e.insert p.1 p.2) e₂)[k]?
  | [], _, _, _, h => by cases h
  | (j, v) :: l, e₁, e₂, k, h => by
    simp only [List.foldl_cons]
    by_cases hk : k ∈ l.map (·.1)
    · exact foldl_insert_keys l _ _ k hk
    · have hkj : k = j ∨ k ∈ l.map (·.1) := by simpa using h
      rcases hkj with hkj | hkj
      swap; · exact absurd hkj hk
      subst hkj
      rw [foldl_get_not hk, foldl_get_not hk, insert_get, insert_get]
      simp
where
  foldl_get_not {e : Std.TreeMap Nat β} {k : Nat} {l : List (Nat × β)} (hk : k ∉ l.map (·.1)) :
      (l.foldl (fun e p => e.insert p.1 p.2) e)[k]? = e[k]? := by
    induction l generalizing e with
    | nil => rfl
    | cons p l ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hk
      simp only [List.foldl_cons]
      rw [ih hk.2, insert_get, ite_eq_right (Ne.symm hk.1)]

theorem foldl_insert_other {β : Type} {e : Std.TreeMap Nat β} {k : Nat} :
    ∀ {l : List (Nat × β)}, k ∉ l.map (·.1) → (l.foldl (fun e p => e.insert p.1 p.2) e)[k]? = e[k]? :=
  fun hk => foldl_insert_keys.foldl_get_not hk

theorem fold_bind {β : Type} : ∀ (ds : List (Nat × Ty)) (vs : List β) (e : Std.TreeMap Nat β),
    (ds.zip vs).foldl (fun env (d, v) => env.insert d.1 v) e = ((ds.map (·.1)).zip vs).foldl (fun e p => e.insert p.1 p.2) e
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | d :: ds, v :: vs, e => by simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons]; exact fold_bind ds vs _

/-- What binding does, as a fold of insertions. -/
theorem bindVals_eq {structs : List (String × List Ty)} {env env₁ : HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (h : H.bindVals structs env ds vs = some env₁) :
    env₁ = ((ds.map (·.1)).zip vs).foldl (fun e p => e.insert p.1 p.2) env ∧ ds.length = vs.length ∧
      ((ds.zip vs).all fun (d, v) => v.fitsIn structs d.2) = true := by
  unfold H.bindVals at h
  split at h
  · next hc =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨fold_bind ds vs env, hc.1, hc.2⟩
  · cases h

/-- Binding succeeds where it succeeded before, whatever the environment. -/
theorem bindVals_any {structs : List (String × List Ty)} {env env₁ : HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (h : H.bindVals structs env ds vs = some env₁) (e : HEnv) :
    H.bindVals structs e ds vs = some (((ds.map (·.1)).zip vs).foldl (fun e p => e.insert p.1 p.2) e) := by
  obtain ⟨-, hl, hf⟩ := bindVals_eq h
  unfold H.bindVals
  rw [ite_eq_left (by simp [hl, hf]), fold_bind]

/-- Both bind the same names to the same values: the same values there, and every other name keeps its own. -/
theorem bindVals_same {structs : List (String × List Ty)} {env' env env₁' : HEnv} {ds : List (Nat × Ty)}
    {vs : List H.Val} (h : H.bindVals structs env' ds vs = some env₁') :
    ∃ env₁, H.bindVals structs env ds vs = some env₁ ∧ (∀ k ∈ ds.map (·.1), env₁'[k]? = env₁[k]?) ∧
      (∀ k, k ∉ ds.map (·.1) → env₁'[k]? = env'[k]?) ∧ ∀ k, k ∉ ds.map (·.1) → env₁[k]? = env[k]? := by
  refine ⟨_, bindVals_any h env, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [(bindVals_eq h).1]
    have hl := (bindVals_eq h).2.1
    exact foldl_insert_keys _ _ _ k (by rw [List.map_fst_zip (by simp [hl])]; exact hk)
  · rw [(bindVals_eq h).1]
    have hl := (bindVals_eq h).2.1
    exact foldl_insert_other (by rw [List.map_fst_zip (by simp [hl])]; exact hk)
  · have hl := (bindVals_eq h).2.1
    exact foldl_insert_other (by rw [List.map_fst_zip (by simp [hl])]; exact hk)

/-- Binding names defined once: each holds its value. -/
theorem bindVals_get_nodup {structs : List (String × List Ty)} {env env₁ : HEnv} {ds : List (Nat × Ty)}
    {vs : List H.Val} (h : H.bindVals structs env ds vs = some env₁) (hnd : (ds.map (·.1)).Nodup) :
    List.Forall₂ (fun d v => env₁[d.1]? = some v) ds vs := by
  obtain ⟨he, hl, -⟩ := bindVals_eq h
  subst he
  have hnd' : (((ds.map (·.1)).zip vs).map (·.1)).Nodup := by
    rw [List.map_fst_zip (by simp [hl])]; exact hnd
  have key : ∀ (ds' : List (Nat × Ty)) (vs' : List H.Val), ds'.length = vs'.length →
      (∀ p ∈ (ds'.map (·.1)).zip vs', p ∈ (ds.map (·.1)).zip vs) →
      List.Forall₂ (fun d v => (((ds.map (·.1)).zip vs).foldl (fun e p => e.insert p.1 p.2) env)[d.1]? = some v) ds' vs' := by
    intro ds'
    induction ds' with
    | nil => intro vs' hl' _; cases vs' with
      | nil => exact .nil
      | cons => simp at hl'
    | cons d ds' ih =>
      intro vs' hl' hsub
      cases vs' with
      | nil => simp at hl'
      | cons v vs' =>
        refine .cons ?_ (ih vs' (by simpa using hl') fun p hp => hsub p (by simp [List.zip_cons_cons, hp]))
        rw [foldl_insert_lookup _ env d.1 hnd', lookup_of_mem_nodup hnd' (hsub (d.1, v) (by simp))]
        rfl
  exact key ds vs hl fun p hp => hp

/-! ## Statements -/

/-- A statement's step depends on its instruction only. -/
theorem hstep_of_inst {cx : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {s₁ s₂ : HStmt}
    (hi : s₁.inst = s₂.inst) {r : SRes H.Val H.State H.Outcome} (h : HStep cx I env st s₁ r) : HStep cx I env st s₂ r := by
  cases h with
  | ok h => exact .ok (hi ▸ h)
  | exit h => exact .exit (hi ▸ h)
  | ub h => exact .ub (hi ▸ h)
  | alloca hs hn ha hf => exact .alloca (hi ▸ hs) hn ha hf
  | objAlloc hs hn ha hf => exact .objAlloc (hi ▸ hs) hn ha hf
  | malloc hs hv hsc hbud ha hf => exact .malloc (hi ▸ hs) hv hsc hbud ha hf
  | exhausted hs hv hsc hbud => exact .exhausted (hi ▸ hs) hv hsc hbud

/-- A statement steps the same in environments that agree on its operands. -/
theorem hstep_agree {cx : H.Ctx} {I : ExecutionEnv} {e₁ e₂ : HEnv} {st : H.State} {s : HStmt}
    (h : ∀ o ∈ s.inst.ops, H.evalOp e₁ o = H.evalOp e₂ o) {r : SRes H.Val H.State H.Outcome}
    (hs : HStep cx I e₁ st s r) : HStep cx I e₂ st s r := by
  refine hstep_mapOps (g := fun o => o) (e₁ := e₁) (e₂ := e₂) (fun o ho => h o ho) ?_
  rw [AddFresh.hstmt_mapOps_id]
  exact hs

theorem pureCopy_mapOps (g : Operand → Operand) (i : HInst) : pureCopy (i.mapOps g) = pureCopy i := by
  cases i with
  | base i => cases i <;> rfl
  | _ => rfl

/-- A pure copy's step is the instruction's result. -/
theorem hstep_pure {cx : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {s : HStmt}
    (hp : pureCopy s.inst = true) {r : SRes H.Val H.State H.Outcome} (h : HStep cx I env st s r) :
    ∃ vs, r = .ok vs st ∧ H.stepInst cx I env st s.inst = .ok vs st := by
  have hpure := (pure_of_pureCopy (cx := cx) (I := I) hp).2 h
  cases h with
  | ok hi => obtain ⟨vs, hvs⟩ := hpure; cases hvs; exact ⟨_, rfl, hi⟩
  | exit hi => obtain ⟨vs, hvs⟩ := hpure; cases hvs
  | ub hi => obtain ⟨vs, hvs⟩ := hpure; cases hvs
  | alloca hs => rw [hs] at hp; simp [pureCopy] at hp
  | objAlloc hs => rw [hs] at hp; simp [pureCopy] at hp
  | malloc hs => rw [hs] at hp; simp [pureCopy] at hp
  | exhausted hs => rw [hs] at hp; simp [pureCopy] at hp

theorem call_of_mapOps {g : Operand → Operand} {i : HInst} {c : String} {as' : List Operand}
    (h : i.mapOps g = .base (.call c as')) : ∃ as, i = .base (.call c as) ∧ as' = as.map g := by
  cases i with
  | base i =>
    cases i with
    | call c' as =>
      simp only [HInst.mapOps, Inst.mapOps, HInst.base.injEq, Inst.call.injEq] at h
      exact ⟨as, by rw [h.1], h.2.symm⟩
    | _ => simp [HInst.mapOps, Inst.mapOps] at h
  | _ => simp [HInst.mapOps] at h

/-- Operands read through images: the input reads what the output read. -/
theorem mapM_img {ids : Nat → Prop} {im : Img} {env' env : HEnv} (h : ImgRel ids im env' env)
    {g : Operand → Operand} : ∀ {as : List Operand} {vs : List H.Val}, (∀ o ∈ as, g o ∈ im.op o) →
      (∀ o ∈ as, ∀ x ∈ o.ids, ids x) → (as.map g).mapM (H.evalOp env') = some vs → as.mapM (H.evalOp env) = some vs
  | [], _, _, _, h' => h'
  | a :: as, vs, hg, hids, h' => by
    simp only [List.map_cons, List.mapM_cons] at h' ⊢
    rcases ha : H.evalOp env' (g a) with _ | v
    · rw [ha] at h'; simp at h'
    rcases hl : (as.map g).mapM (H.evalOp env') with _ | ws
    · rw [ha, hl] at h'; simp at h'
    rw [ha, hl] at h'
    rw [evalOp_img h (hids a (List.mem_cons_self ..)) (hg a (List.mem_cons_self ..)) ha,
      mapM_img h (fun o ho => hg o (List.mem_cons_of_mem _ ho)) (fun o ho => hids o (List.mem_cons_of_mem _ ho)) hl]
    exact h'

/-! ## The statements both run -/

/-- Where the statements both run end: the same state and related environments, the same halt, or an input halt that excuses. -/
def BodyRel {cx : H.Ctx} {I : ExecutionEnv} (ids : Nat → Prop) (im : Img) (b' b : (HLang cx I).BO) : Prop :=
  match b, b' with
  | .halt x, b' => (x = .ub ∨ x = .exhausted) ∨ b' = .halt x
  | .cont e st, .cont e' st' => st' = st ∧ ImgRel ids im e' e
  | .cont _ _, .halt _ => False

theorem inSet_insert (m : NatMap Unit) (k j : Nat) : inSet (m.insert j ()) k = (inSet m k || k == j) := by
  simp only [inSet, Steps.NatMap.find?_insert]
  by_cases h : k = j <;> simp [h]

theorem inSet_fold (ds : List (Nat × Ty)) : ∀ (m : NatMap Unit) (k : Nat),
    inSet (ds.foldl (fun m d => m.insert d.1 ()) m) k = (inSet m k || (ds.map (·.1)).contains k) := by
  induction ds with
  | nil => intro m k; simp
  | cons d ds ih =>
    intro m k
    simp only [List.foldl_cons, ih, inSet_insert, List.map_cons, List.contains_cons]
    cases inSet m k <;> cases (k == d.1) <;> simp [Bool.or_comm]

theorem Img.same_same (im : Img) (rb₁ rb₂ : Nat → Bool) :
    (im.same rb₁).same rb₂ = im.same fun k => rb₁ k || rb₂ k := by
  funext k
  simp only [Img.same]
  by_cases h₂ : rb₂ k = true
  · simp [h₂]
  · by_cases h₁ : rb₁ k = true
    · simp [h₁, h₂, keepBy]
    · simp only [h₂, h₁, Bool.false_eq_true, ↓reduceIte, Bool.or_self, keepBy, List.filter_filter]
      congr 1
      funext y
      cases y <;> simp [Bool.and_comm]

section walk

variable {cx : H.Ctx} {I : ExecutionEnv} {C' C : CallRel (HLang cx I)} {ids : Nat → Prop}

/-- The statements both run, in lockstep: the input's run ends as the output's does, with the images of the names both bound. -/
theorem walkSame_sim (hC : CallLe (Rel.eqSub (HLang cx I)) C' C) {im : Img} :
    ∀ {ss ss' : List HStmt} {seen seen' : NatMap Unit} {env' env : (HLang cx I).Env} {st : (HLang cx I).St}
      {b' : (HLang cx I).BO}, walkSame true im seen ss ss' = .ok seen' → ss'.length = ss.length →
      (∀ s ∈ ss, ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, ids x) →
      ImgRel ids (im.same (inSet seen)) env' env →
      ExecBodyO (HLang cx I) C' env' ss' st b' →
      ∃ b, ExecBodyO (HLang cx I) C env ss st b ∧ BodyRel ids (im.same (inSet seen')) b' b
  | [], ss', seen, seen', env', env, st, b', hw, hl, _, hrel, hx => by
    cases ss' with
    | cons => simp at hl
    | nil =>
      simp only [walkSame, Except.ok.injEq] at hw
      subst hw
      cases hx
      exact ⟨_, .nil, rfl, hrel⟩
  | s :: ss, [], _, _, _, _, _, _, _, hl, _, _, _ => by simp at hl
  | s :: ss, s' :: ss', seen, seen', env', env, st, b', hw, hl, hids, hrel, hx => by
    simp only [walkSame, Bool.true_and] at hw
    split at hw
    · cases hw
    rename_i hm
    simp only [Bool.and_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
      Bool.not_eq_false] at hm
    obtain ⟨hd, hmi⟩ := hm
    simp only [decide_eq_true_eq] at hd
    simp only [matchInst, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, opIn_iff] at hmi
    obtain ⟨hi, hg⟩ := hmi
    have hs' : s' = s.mapOps (pairMap s.inst.ops s'.inst.ops) := by
      cases s'; simp only [HStmt.mapOps] at hd hi ⊢; rw [hd, ← hi]
    have hids₁ := hids s (List.mem_cons_self ..)
    have hids₂ : ∀ s ∈ ss, ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, ids x := fun s hs => hids s (List.mem_cons_of_mem _ hs)
    have hl' : ss'.length = ss.length := by simpa using hl
    -- the images after the statement
    have hnext : ∀ {env₁' env₁ : HEnv}, (∀ k ∈ s.dsts.map (·.1), env₁'[k]? = env₁[k]?) →
        (∀ k, k ∉ s.dsts.map (·.1) → env₁'[k]? = env'[k]?) → (∀ k, k ∉ s.dsts.map (·.1) → env₁[k]? = env[k]?) →
        ImgRel ids (im.same (inSet (s.dsts.foldl (fun m d => m.insert d.1 ()) seen))) env₁' env₁ := by
      intro env₁' env₁ hk ho hi'
      have := hrel.same (rb := fun k => (s.dsts.map (·.1)).contains k)
        (fun k hk' => hk k (by simpa using hk')) (fun m hm => ho m (by simpa using hm))
        (fun m hm => hi' m (by simpa using hm))
      rw [Img.same_same] at this
      have he : (fun k => inSet seen k || (s.dsts.map (·.1)).contains k) =
          inSet (s.dsts.foldl (fun m d => m.insert d.1 ()) seen) := by
        funext k; rw [inSet_fold]
      rw [he] at this
      exact this
    cases hx with
    | step hst hb hr =>
      rw [hs'] at hst
      have hin := hstep_img hrel hg hids₁ hst
      rw [hs'] at hb
      obtain ⟨env₁, hb₁, hk, ho, hi'⟩ := bindVals_same (env := env) hb
      obtain ⟨b, hb', hrel'⟩ := walkSame_sim hC hw hl' hids₂ (hnext hk ho hi') hr
      exact ⟨b, .step hin hb₁ hb', hrel'⟩
    | halt hst =>
      rw [hs'] at hst
      exact ⟨_, .halt (hstep_img hrel hg hids₁ hst), Or.inr rfl⟩
    | call hcs ha hc hb hr =>
      rw [hSyn_call] at hcs
      rw [hs'] at hcs
      obtain ⟨as, has, rfl⟩ := call_of_mapOps hcs
      have hcs₀ : hSyn.call? s = some (_, as) := hSyn_call.mpr has
      have hops : ∀ o ∈ as, o ∈ s.inst.ops := by intro o ho; simp [has, HInst.ops, Inst.args, ho]
      have hin := mapM_img hrel (fun o ho => hg o (hops o ho)) (fun o ho => hids₁ o (hops o ho)) ha
      obtain ⟨o, ho, hor⟩ := hC () _ _ _ _ _ _ (Rel.forall₂_eq _) rfl hc
      rcases hor with ⟨x, rfl, hx⟩ | hor
      · exact ⟨_, .callHalt hcs₀ hin ho, Or.inl hx⟩
      · cases o with
        | halt x => exact hor.elim
        | ret rs₁ st₁ =>
          obtain ⟨_, _, hrs, hst₁⟩ := hor
          obtain rfl := Rel.eqWith_vals hrs
          have hst₁' : _ = st₁ := hst₁
          subst hst₁'
          rw [hs'] at hb
          obtain ⟨env₁, hb₁, hk, ho', hi'⟩ := bindVals_same (env := env) hb
          obtain ⟨b, hb', hrel'⟩ := walkSame_sim hC hw hl' hids₂ (hnext hk ho' hi') hr
          exact ⟨b, .call hcs₀ hin ho hb₁ hb', hrel'⟩
    | callHalt hcs ha hc =>
      rw [hSyn_call] at hcs
      rw [hs'] at hcs
      obtain ⟨as, has, rfl⟩ := call_of_mapOps hcs
      have hcs₀ : hSyn.call? s = some (_, as) := hSyn_call.mpr has
      have hops : ∀ o ∈ as, o ∈ s.inst.ops := by intro o ho; simp [has, HInst.ops, Inst.args, ho]
      have hin := mapM_img hrel (fun o ho => hg o (hops o ho)) (fun o ho => hids₁ o (hops o ho)) ha
      obtain ⟨o, ho, hor⟩ := hC () _ _ _ _ _ _ (Rel.forall₂_eq _) rfl hc
      rcases hor with ⟨x, rfl, hx⟩ | hor
      · exact ⟨_, .callHalt hcs₀ hin ho, Or.inl hx⟩
      · cases o with
        | ret rs st₁ => exact hor.elim
        | halt x =>
          have hx : _ = x := hor
          subst hx
          exact ⟨_, .callHalt hcs₀ hin ho, Or.inr rfl⟩

end walk

/-! ## The copies -/

section copies

variable {cx : H.Ctx} {I : ExecutionEnv}

/-- A copy's equation holds in `env'` and the state `st`: it gives, in that state, the values its names have, at their types. -/
def CopyOk (cx : H.Ctx) (I : ExecutionEnv) (env' : HEnv) (st : H.State) (s' : HStmt) : Prop :=
  ∃ vs, HStep cx I env' st s' (.ok vs st) ∧ List.Forall₂ (fun d v => env'[d.1]? = some v) s'.dsts vs ∧
    ∃ e, H.bindVals cx.structs env' s'.dsts vs = some e

theorem forall₂_env {e₁ e₂ : HEnv} : ∀ {ds : List (Nat × Ty)} {vs : List H.Val},
    List.Forall₂ (fun d v => e₁[d.1]? = some v) ds vs → (∀ d ∈ ds, e₂[d.1]? = e₁[d.1]?) →
      List.Forall₂ (fun d v => e₂[d.1]? = some v) ds vs
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, he => .cons ((he _ (List.mem_cons_self ..)).trans h)
      (forall₂_env hs fun d hd => he d (List.mem_cons_of_mem _ hd))

theorem poolDsts_cons (s : HStmt) (rest : List HStmt) : poolDsts (s :: rest) = s.dsts.map (·.1) ++ poolDsts rest := rfl

/-- The output runs its copies: they end normally in the same state, bind only their names, and at the end each copy's equation
    holds. -/
theorem pool_run {C' : CallRel (HLang cx I)} :
    ∀ {pool : List HStmt} {env' : (HLang cx I).Env} {st : (HLang cx I).St} {b' : (HLang cx I).BO},
      (∀ s ∈ pool, pureCopy s.inst = true) → (poolDsts pool).Nodup → stable pool = true →
      ExecBodyO (HLang cx I) C' env' pool st b' →
      ∃ env'₂, b' = .cont env'₂ st ∧ (∀ m, m ∉ poolDsts pool → env'₂[m]? = env'[m]?) ∧
        ∀ s ∈ pool, CopyOk cx I env'₂ st s
  | [], _, _, _, _, _, _, hx => by
    cases hx
    exact ⟨_, rfl, fun _ _ => rfl, fun _ h => by cases h⟩
  | s :: rest, env', st, b', hp, hnd, hst, hx => by
    have hps := hp s (List.mem_cons_self ..)
    rw [poolDsts_cons] at hnd
    have hnd₁ := (List.nodup_append.mp hnd).1
    have hnd₂ := (List.nodup_append.mp hnd).2.1
    have hdis := (List.nodup_append.mp hnd).2.2
    simp only [stable, Bool.and_eq_true, List.all_eq_true] at hst
    cases hx with
    | step hs hb hr =>
      obtain ⟨_, hr', -⟩ := hstep_pure hps hs
      cases hr'
      obtain ⟨env'₂, rfl, hframe, hcopies⟩ :=
        pool_run (fun s hs => hp s (List.mem_cons_of_mem _ hs)) hnd₂ hst.2 hr
      have hb₁ := bindVals_same (env := env') hb
      obtain ⟨-, -, -, hother, -⟩ := hb₁
      refine ⟨env'₂, rfl, fun m hm => ?_, fun s' hs' => ?_⟩
      · rw [poolDsts_cons, List.mem_append, not_or] at hm
        rw [hframe m hm.2, hother m hm.1]
      · rcases List.mem_cons.mp hs' with rfl | hs'
        · -- the first copy: its operands and its names keep their values to the end
          have hagree : ∀ o ∈ s'.inst.ops, H.evalOp env' o = H.evalOp env'₂ o := by
            intro o ho
            have h₀ := hst.1 o ho
            cases o with
            | imm => rfl
            | var m =>
              simp only [Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at h₀
              have hm : m ∉ poolDsts (s' :: rest) := fun hm => h₀ m hm rfl
              rw [poolDsts_cons, List.mem_append, not_or] at hm
              show env'[m]? = env'₂[m]?
              rw [hframe m hm.2, hother m hm.1]
          refine ⟨_, hstep_agree hagree hs, ?_, _, bindVals_any hb env'₂⟩
          refine forall₂_env (bindVals_get_nodup hb hnd₁) fun d hd => hframe d.1 fun hm =>
            hdis d.1 (List.mem_map_of_mem hd) d.1 hm rfl
        · exact hcopies s' hs'
    | halt hs =>
      obtain ⟨vs, hr', -⟩ := hstep_pure hps hs
      cases hr'
    | call hcs =>
      rw [hSyn_call] at hcs
      rw [hcs] at hps
      simp [pureCopy] at hps
    | callHalt hcs =>
      rw [hSyn_call] at hcs
      rw [hcs] at hps
      simp [pureCopy] at hps

end copies

/-! ## The statements the input alone runs, computed by copies -/

section hops

variable {cx : H.Ctx} {I : ExecutionEnv} {ids : Nat → Prop}

/-- The images of a view are its own outside its names. -/
def View.Ok (v : View) : Prop := ∀ k, k ∉ v.keys → v.im k = [.var k]

/-- What copies compute: each copy of the pool is pure and its equation holds at the end of the output block. -/
def CopiesOk (cx : H.Ctx) (I : ExecutionEnv) (env' : HEnv) (st : H.State) (pool : List HStmt) : Prop :=
  ∀ s' ∈ pool, pureCopy s'.inst = true ∧ CopyOk cx I env' st s'

theorem Img.setMany_other : ∀ (ps : List (Nat × List Operand)) (im : Img) {k : Nat}, k ∉ ps.map (·.1) →
    im.setMany ps k = im k
  | [], _, _, _ => rfl
  | (j, l) :: ps, im, k, hk => by
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    simp only [Img.setMany]
    rw [Img.setMany_other ps _ hk.2]
    simp [Img.set, hk.1]

theorem View.set_im (v : View) (k : Nat) (l : List Operand) : (v.set k l).im = v.im.set k l := rfl

theorem View.foldl_set (ps : List (Nat × List Operand)) : ∀ (v : View),
    (ps.foldl (fun v p => v.set p.1 p.2) v).im = v.im.setMany ps ∧
      ∀ k, k ∈ (ps.foldl (fun v p => v.set p.1 p.2) v).keys ↔ k ∈ v.keys ∨ k ∈ ps.map (·.1) := by
  induction ps with
  | nil => intro v; simp [Img.setMany]
  | cons p ps ih =>
    intro v
    obtain ⟨h₁, h₂⟩ := ih (v.set p.1 p.2)
    refine ⟨by rw [List.foldl_cons, h₁]; rfl, fun k => ?_⟩
    rw [List.foldl_cons, h₂ k]
    simp only [View.set, List.mem_cons, List.map_cons]
    tauto

/-- The input alone binds the names `ds` to the values `vs`, each held in the output by its images `ls`. -/
theorem ImgRel.setZip {env' : HEnv} : ∀ (ds : List Nat) (ls : List (List Operand)) (vs : List H.Val) {im : Img} {env : HEnv},
    ImgRel ids im env' env → ls.length = ds.length → vs.length = ds.length →
    (∀ (j : Nat) l v, ls[j]? = some l → vs[j]? = some v → ∀ y ∈ l, ∀ w, H.evalOp env' y = some w → w = v) →
    ImgRel ids (im.setMany (ds.zip ls)) env' ((ds.zip vs).foldl (fun e p => e.insert p.1 p.2) env)
  | [], _, _, _, _, h, _, _, _ => by simpa [Img.setMany] using h
  | d :: ds, l :: ls, v :: vs, _, _, h, hl, hv, hi => by
    simp only [List.zip_cons_cons, Img.setMany, List.foldl_cons]
    refine ImgRel.setZip ds ls vs (h.set fun y hy w hw => hi 0 l v rfl rfl y hy w hw) (by simpa using hl)
      (by simpa using hv) fun j l' v' hl' hv' => hi (j + 1) l' v' (by simpa using hl') (by simpa using hv')
  | _ :: _, [], _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, hv, _ => by simp at hv

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
    ∀ (j : Nat) a b, l₁[j]? = some a → l₂[j]? = some b → R a b
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons hab hs, 0, _, _, h₁, h₂ => by simp at h₁ h₂; subst h₁; subst h₂; exact hab
  | _, _, .cons _ hs, j + 1, a, b, h₁, h₂ => forall₂_getElem? hs j a b (by simpa using h₁) (by simpa using h₂)

/-- An input statement that copies compute: the input steps as a copy did, binds its names, and its values get the copies' as
    images. -/
theorem hopStmt_sim {env' env : HEnv} {st : H.State} {pool : List HStmt} (hp : CopiesOk cx I env' st pool)
    {v v' : View} {s : HStmt} (h : hopStmt v pool s = some v') (hrel : ImgRel ids v.im env' env)
    (hids : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, ids x) :
    ∃ vs env₁, HStep cx I env st s (.ok vs st) ∧ H.bindVals cx.structs env s.dsts vs = some env₁ ∧
      ImgRel ids v'.im env' env₁ ∧ (v.Ok → v'.Ok) := by
  unfold hopStmt at h
  -- each copy that computes `s` gives the input's step, with its values
  have hit : ∀ s' ∈ pool, (decide (s'.dsts.map (·.2) = s.dsts.map (·.2)) && matchInst v.im s.inst s'.inst) = true →
      s'.dsts.map (·.2) = s.dsts.map (·.2) ∧ pureCopy s.inst = true ∧
      ∃ vs, HStep cx I env st s (.ok vs st) ∧ List.Forall₂ (fun d v => env'[d.1]? = some v) s'.dsts vs ∧
        ∃ e, H.bindVals cx.structs env' s'.dsts vs = some e := by
    intro s' hs' hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, matchInst, List.all_eq_true, opIn_iff] at hm
    obtain ⟨ht, hi, hg⟩ := hm
    obtain ⟨hpc, vs, hst, hf, hb⟩ := hp s' hs'
    refine ⟨ht, by rw [hi, pureCopy_mapOps] at hpc; exact hpc, vs,
      hstep_img hrel hg hids (hstep_of_inst (s₂ := s.mapOps _) hi hst), hf, hb⟩
  generalize hhs : pool.filterMap (fun s' =>
      if (decide (s'.dsts.map (·.2) = s.dsts.map (·.2)) && matchInst v.im s.inst s'.inst) = true then
        some (s'.dsts.map (·.1)) else none) = hs at h
  have hmem : ∀ ys ∈ hs, ∃ s' ∈ pool, (decide (s'.dsts.map (·.2) = s.dsts.map (·.2)) &&
      matchInst v.im s.inst s'.inst) = true ∧ ys = s'.dsts.map (·.1) := by
    intro ys hys
    rw [← hhs, List.mem_filterMap] at hys
    obtain ⟨s', hs', hy⟩ := hys
    split at hy
    · cases hy; exact ⟨s', hs', ‹_›, rfl⟩
    · cases hy
  cases hs with
  | nil => cases h
  | cons ys₀ hs =>
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨s₀, hs₀, hc₀, -⟩ := hmem ys₀ (List.mem_cons_self ..)
    obtain ⟨ht₀, hpure, vs, hst, -, e, hb₀⟩ := hit s₀ hs₀ hc₀
    obtain ⟨-, hl₀, hf₀⟩ := bindVals_eq hb₀
    have hl : s.dsts.length = vs.length := by
      rw [← List.length_map (f := (·.2)), ← ht₀, List.length_map]; exact hl₀
    have hfit : ((s.dsts.zip vs).all fun (d, v) => v.fitsIn cx.structs d.2) = true := by
      have key : ∀ (ds₁ ds₂ : List (Nat × Ty)) (ws : List H.Val), ds₁.map (·.2) = ds₂.map (·.2) →
          ((ds₁.zip ws).all fun (d, v) => v.fitsIn cx.structs d.2) =
            ((ds₂.zip ws).all fun (d, v) => v.fitsIn cx.structs d.2) := by
        intro ds₁
        induction ds₁ with
        | nil => intro ds₂ ws h; cases ds₂ <;> simp_all
        | cons d ds₁ ih =>
          intro ds₂ ws h
          cases ds₂ with
          | nil => simp at h
          | cons d₂ ds₂ =>
            cases ws with
            | nil => rfl
            | cons w ws =>
              simp only [List.map_cons, List.cons.injEq] at h
              simp only [List.zip_cons_cons, List.all_cons, h.1, ih ds₂ ws h.2]
      rw [key s.dsts s₀.dsts vs ht₀.symm]; exact hf₀
    have hb : H.bindVals cx.structs env s.dsts vs =
        some (((s.dsts.map (·.1)).zip vs).foldl (fun e p => e.insert p.1 p.2) env) := by
      unfold H.bindVals
      rw [ite_eq_left (by simp [hl, hfit]), fold_bind]
    refine ⟨vs, _, hst, hb, ?_, fun hok => ?_⟩
    · obtain ⟨him, -⟩ := View.foldl_set ((s.dsts.map (·.1)).zip ((List.range s.dsts.length).map (hitImgs (ys₀ :: hs)))) v
      rw [him]
      refine ImgRel.setZip _ _ vs hrel (by simp) (by simp [hl]) fun j l w hl' hw y hy w' hw' => ?_
      simp only [List.getElem?_map] at hl'
      have hj : j < s.dsts.length := by
        obtain ⟨hj', -⟩ := List.getElem?_eq_some_iff.mp hw; omega
      rw [List.getElem?_range hj] at hl'
      simp only [Option.map_some, Option.some.injEq] at hl'
      subst hl'
      simp only [hitImgs, List.mem_map] at hy
      obtain ⟨ys, hys, rfl⟩ := hy
      obtain ⟨s', hs', hc', rfl⟩ := hmem ys hys
      obtain ⟨ht', -, vs', hst', hf', -⟩ := hit s' hs' hc'
      have hdet : vs' = vs := by
        obtain ⟨_, h₁, e₁⟩ := hstep_pure hpure hst
        obtain ⟨_, h₂, e₂⟩ := hstep_pure hpure hst'
        cases h₁; cases h₂; rw [e₁] at e₂; cases e₂; rfl
      subst hdet
      have hj' : j < s'.dsts.length := by
        rw [← List.length_map (f := (·.2)), ht', List.length_map]; exact hj
      have hget : (s'.dsts.map (·.1)).getD j 0 = s'.dsts[j].1 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj']
      have := forall₂_getElem? hf' j s'.dsts[j] w (List.getElem?_eq_getElem hj') hw
      simp only [hget] at hw'
      have hw'' : env'[s'.dsts[j].1]? = some w' := hw'
      rw [this] at hw''
      exact (Option.some.inj hw'').symm
    · obtain ⟨him, hkeys⟩ :=
        View.foldl_set ((s.dsts.map (·.1)).zip ((List.range s.dsts.length).map (hitImgs (ys₀ :: hs)))) v
      intro k hk
      rw [hkeys, not_or] at hk
      rw [him, Img.setMany_other _ _ hk.2]
      exact hok k hk.1
/-- The statements of a hop, each computed by copies: the input runs them to the end, in the same state. -/
theorem hopBody_sim {C : CallRel (HLang cx I)} {env' : HEnv} {st : H.State} {pool : List HStmt}
    (hp : CopiesOk cx I env' st pool) :
    ∀ {ss : List HStmt} {v v' : View} {env : HEnv}, hopBody pool v ss = .ok v' → ImgRel ids v.im env' env →
      (∀ s ∈ ss, ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, ids x) →
      ∃ env₁, ExecBodyO (HLang cx I) C env ss st (.cont env₁ st) ∧ ImgRel ids v'.im env' env₁ ∧ (v.Ok → v'.Ok)
  | [], v, v', env, h, hrel, _ => by
    simp only [hopBody, Except.ok.injEq] at h
    subst h
    exact ⟨env, .nil, hrel, id⟩
  | s :: ss, v, v', env, h, hrel, hids => by
    simp only [hopBody] at h
    split at h
    · rename_i v₁ hv₁
      obtain ⟨vs, env₁, hst, hb, hrel₁, hok₁⟩ := hopStmt_sim hp hv₁ hrel (hids s (List.mem_cons_self ..))
      obtain ⟨env₂, hx, hrel₂, hok₂⟩ := hopBody_sim hp h hrel₁ fun s hs => hids s (List.mem_cons_of_mem _ hs)
      exact ⟨env₂, .step hst hb hx, hrel₂, hok₂ ∘ hok₁⟩
    · cases h

end hops

/-! ## What the check reads of the pair -/

section ctx

variable {f f' : HFunc}

theorem Ctx.B_find (f f' : HFunc) (b : Nat) : (Ctx.of f f').B.find? b = f.block? b := by
  simp [Ctx.of, Steps.NatMap.find?_ofListBy, HFunc.block?]

theorem Ctx.B'_find (f f' : HFunc) (b : Nat) : (Ctx.of f f').B'.find? b = f'.block? b := by
  simp [Ctx.of, Steps.NatMap.find?_ofListBy, HFunc.block?]

theorem lookup_unit_isSome : ∀ (ks : List Nat) (k : Nat), ((ks.map (·, ())).lookup k).isSome = true ↔ k ∈ ks
  | [], _ => by simp
  | j :: ks, k => by
    simp only [List.map_cons, List.lookup_cons, List.mem_cons]
    by_cases hkj : k = j
    · subst hkj; simp
    · have : (k == j) = false := by simpa using hkj
      simp only [this, hkj, false_or]
      exact lookup_unit_isSome ks k

theorem Ctx.isId_iff (f f' : HFunc) (k : Nat) : (Ctx.of f f').isId k = true ↔ k ∈ f.ids := by
  simp only [Ctx.isId, Ctx.of, Steps.NatMap.find?_ofList]
  exact lookup_unit_isSome _ _

theorem Ctx.decl_find {f f' : HFunc} {v : Nat} {ty : Ty} (h : (Ctx.of f f').decl.find? v = some ty) : f.Decl v ty := by
  simp only [Ctx.of, Steps.NatMap.find?_ofList] at h
  exact DefinedH.decl_of_lookup h

theorem inSet_setOf (ks : List Nat) (k : Nat) : inSet (setOf ks) k = true ↔ k ∈ ks := by
  simp only [inSet, setOf, Steps.NatMap.find?_ofList]
  exact lookup_unit_isSome _ _

end ctx

/-! ## Entering a block the input alone or both enter -/

section enter

variable {cx : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}

theorem immFits_fits {b n : Nat} {ty : Ty} (h : immFits b n ty = true) (structs : List (String × List Ty)) :
    (H.Val.int b n).fitsIn structs ty = true := by
  cases ty <;> simp_all [immFits, Val.fitsIn]

/-- Witness-parameterized `enter_typed`: the input enters a reachable block whose phis are typed on the edge. -/
theorem enter_typedW {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {env : HEnv} {p b : Nat} {blk : HBlock}
    (hi : DefinedH.BlockInvW f T cx.structs env (some p) b) (hb : f.block? b = some blk)
    (hty : phisTyped (Ctx.of f f') blk.phis p = true) :
    ∃ env₁, (HLang cx I).enter env (some p) blk = some env₁ ∧
      ∀ k, env₁[k]? = match (phiIns blk.phis p).lookup k with
        | some o => H.evalOp env o
        | none => env[k]? := by
  simp only [phisTyped, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hty
  obtain ⟨hnd, hall⟩ := hty
  have hops := DefinedH.phi_operandW hP hi hb
  -- every phi's entry evaluates, to a value that fits the phi's type
  have key : ∀ phis : List Phi, (∀ φ ∈ phis, φ ∈ blk.phis) →
      ∃ vals, phis.mapM (fun φ => some p >>= Steps.inc φ >>= H.evalOp env) = some vals ∧
        List.Forall₂ (fun φ v => v.fitsIn cx.structs φ.ty = true) phis vals := by
    intro phis
    induction phis with
    | nil => intro _; exact ⟨[], rfl, .nil⟩
    | cons φ phis ih =>
      intro hsub
      obtain ⟨vals, hm, hf⟩ := ih fun ψ hψ => hsub ψ (List.mem_cons_of_mem _ hψ)
      have hφ := hsub φ (List.mem_cons_self ..)
      obtain ⟨o, ho, val, hval, hfit⟩ := hops φ hφ
      have hty := hall φ hφ
      rw [ho] at hty
      have hfits : val.fitsIn cx.structs φ.ty = true := by
        cases o with
        | imm b n =>
          simp only [H.evalOp, Option.some.injEq] at hval
          subst hval
          exact immFits_fits hty _
        | var v =>
          simp only [decide_eq_true_eq] at hty
          exact hfit v φ.ty rfl (Ctx.decl_find hty)
      refine ⟨val :: vals, ?_, .cons hfits hf⟩
      rw [List.mapM_cons, hm]
      simp [ho, hval]
  obtain ⟨vals, hm, hf⟩ := key blk.phis fun _ h => h
  have key2 : ∀ (phis : List Phi) (vs : List H.Val), List.Forall₂ (fun φ v => v.fitsIn cx.structs φ.ty = true) phis vs →
      ∀ x ∈ (phis.map fun φ => (φ.dst, φ.ty)).zip vs, x.2.fitsIn cx.structs x.1.2 = true := by
    intro phis vs h
    induction h with
    | nil => intro x hx; simp at hx
    | cons h₁ _ ih =>
      intro x hx
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h₁
      · exact ih x hx
  have hc : ((blk.phis.map fun φ => (φ.dst, φ.ty)).length == vals.length &&
      ((blk.phis.map fun φ => (φ.dst, φ.ty)).zip vals).all (fun (d, v) => v.fitsIn cx.structs d.2)) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true]
    exact ⟨hf.length_eq, fun x hx => key2 _ _ hf x hx⟩
  have he : (HLang cx I).enter env (some p) blk =
      some (((blk.phis.map fun φ => (φ.dst, φ.ty)).zip vals).foldl (fun env (d, v) => env.insert d.1 v) env) := by
    show (blk.phis.mapM fun φ => some p >>= Steps.inc φ >>= H.evalOp env) >>= _ = _
    rw [hm]
    show H.bindVals cx.structs env (blk.phis.map fun φ => (φ.dst, φ.ty)) vals = _
    unfold H.bindVals
    simp only [hc, ↓reduceIte]
  exact ⟨_, he, enter_get he hnd⟩

/-- The input enters a reachable block whose phis are typed on the edge: it binds each phi to its entry's value. -/
theorem enter_typed (hP : hPre f = true) {env : HEnv} {p b : Nat} {blk : HBlock}
    (hi : DefinedH.BlockInv f cx.structs env (some p) b) (hb : f.block? b = some blk)
    (hty : phisTyped (Ctx.of f f') blk.phis p = true) :
    ∃ env₁, (HLang cx I).enter env (some p) blk = some env₁ ∧
      ∀ k, env₁[k]? = match (phiIns blk.phis p).lookup k with
        | some o => H.evalOp env o
        | none => env[k]? :=
  enter_typedW hP hi hb hty

end enter

/-! ## Deciding a hop's branch -/

section decide

variable {ids : Nat → Prop}

/-- What a fact says of an operand's value at the end of the output block, in the state `st`. -/
def Fact.Holds (st : H.State) (env' : HEnv) (o : Operand) : Fact → Prop
  | .word n => ∃ v, H.evalOp env' o = some v ∧ v.isScalar = true ∧ st.word v = n
  | .nonzero => ∃ v, H.evalOp env' o = some v ∧ v.isScalar = true ∧ st.word v ≠ 0

/-- A fact about an image of an operand holds of the operand in the input. -/
theorem factOf_sound {im : Img} {kn : Operand → Option Fact} {env' env : HEnv} {st : H.State}
    (hrel : ImgRel ids im env' env) (hkn : ∀ o fact, kn o = some fact → fact.Holds st env' o) {o : Operand}
    (hids : ∀ x ∈ o.ids, ids x) {fact : Fact} (h : factOf im kn o = some fact) : fact.Holds st env o := by
  obtain ⟨y, hy, hky⟩ := List.exists_of_findSome?_eq_some h
  have hf := hkn y fact hky
  cases fact with
  | word n =>
    obtain ⟨v, hv, hsc, hw⟩ := hf
    exact ⟨v, evalOp_img hrel hids hy hv, hsc, hw⟩
  | nonzero =>
    obtain ⟨v, hv, hsc, hw⟩ := hf
    exact ⟨v, evalOp_img hrel hids hy hv, hsc, hw⟩

/-- The cases of a `br_table` whose keys are immediates evaluate to their words. -/
theorem cases_imm (w : H.Val → Nat) (hw : ∀ b k, w (.int b k) = k) (env : HEnv) :
    ∀ (cs : List (Operand × Nat)), allImm cs = true →
      cs.mapM (H.caseEval w env) = some (immCases cs)
  | [], _ => rfl
  | (o, t) :: cs, h => by
    simp only [allImm, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ho, hcs⟩ := h
    cases o with
    | var => simp at ho
    | imm b k =>
      rw [List.mapM_cons, cases_imm w hw env cs hcs]
      simp [H.caseEval, H.evalOp, H.scalarWord, Val.isScalar, hw, immCases]

theorem find_imm_cases (n : Nat) (cs : List (Nat × Nat)) :
    (cs.find? (·.1 == n)).map (·.2) = (cs.find? (·.1 == n)).map (·.2) := rfl

/-- A hop's terminator goes where the facts decide. -/
theorem decideTerm_sound {I : ExecutionEnv} {im : Img} {kn : Operand → Option Fact} {env' env : HEnv} {st : H.State}
    (hrel : ImgRel ids im env' env) (hkn : ∀ o fact, kn o = some fact → fact.Holds st env' o) {t : HTerm}
    (hids : ∀ o ∈ t.ops, ∀ x ∈ o.ids, ids x) {d : Nat} (h : decideTerm im kn t = some d) :
    H.stepTerm I env st t = .goto d := by
  have hw : ∀ b k, st.word (.int b k) = k := fun _ _ => rfl
  cases t with
  | base t =>
    cases t with
    | jump d' =>
      simp only [decideTerm, Option.some.injEq] at h
      subst h
      rfl
    | br a nz z =>
      have ha : ∀ x ∈ a.ids, ids x := hids a (by simp [HTerm.ops, Term.args])
      simp only [decideTerm] at h
      split at h
      · rename_i n hf
        obtain ⟨v, hv, hsc, hwv⟩ := factOf_sound hrel hkn ha hf
        simp only [Option.some.injEq] at h
        subst h
        simp [H.stepTerm, hv, hsc, hwv]
      · rename_i hf
        obtain ⟨v, hv, hsc, hwv⟩ := factOf_sound hrel hkn ha hf
        simp only [Option.some.injEq] at h
        subst h
        simp [H.stepTerm, hv, hsc, hwv]
      · cases h
    | brTable sc dflt cs =>
      have ha : ∀ x ∈ sc.ids, ids x := hids sc (by simp [HTerm.ops, Term.args])
      simp only [decideTerm] at h
      split at h
      · rename_i n hf
        obtain ⟨v, hv, hsc, hwv⟩ := factOf_sound hrel hkn ha hf
        simp only [tableDest] at h
        split at h
        · rename_i hall
          simp only [H.stepTerm, hv, cases_imm st.word hw env cs hall, hsc, ↓reduceIte, hwv]
          rw [h]
        · cases h
      · cases h
    | _ => simp [decideTerm] at h
  | _ => simp [decideTerm] at h

end decide

/-! ## A hop the input alone runs -/

section hop

variable {cx : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}

theorem View.enterIn_ok {v : View} (hv : v.Ok) (ins : List (Nat × Operand)) : (v.enterIn ins).Ok := by
  intro k hk
  simp only [View.enterIn, List.mem_append, not_or, List.mem_map] at hk
  simp only [View.enterIn, Img.enter, enterImgs, List.map_nil, List.contains_nil, keepBy, List.filter_nil,
    List.map_nil, List.append_nil]
  rw [lookup_none_of_not_mem ins k fun p hp hpk => hk.2 ⟨p, hp, hpk⟩]
  simp only [hv k hk.1]
  simp

/-- Witness-parameterized `hop_body`. -/
theorem hop_bodyW {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {C : CallRel (HLang cx I)} {pool : List HStmt}
    {env' env : HEnv} {st : H.State}
    (hp : CopiesOk cx I env' st pool) {prev h : Nat} {hb : HBlock} {v v' : View}
    (hblk : f.block? h = some hb) (hty : phisTyped (Ctx.of f f') hb.phis prev = true)
    (hbody : hopBody pool (v.enterIn (phiIns hb.phis prev)) hb.body = .ok v')
    (hi : DefinedH.BlockInvW f T cx.structs env (some prev) h) (hrel : ImgRel (· ∈ f.ids) v.im env' env) :
    ∃ env₁ env₂, (HLang cx I).enter env (some prev) hb = some env₁ ∧
      ExecBodyO (HLang cx I) C env₁ hb.body st (.cont env₂ st) ∧ ImgRel (· ∈ f.ids) v'.im env' env₂ ∧ (v.Ok → v'.Ok) := by
  have hmem : hb ∈ f.blocks := List.mem_of_find?_eq_some hblk
  have hin := HFunc.blockIn hmem
  obtain ⟨env₁, he, hget⟩ := enter_typedW (f' := f') (I := I) hP hi hblk hty
  have hrel₁ : ImgRel (· ∈ f.ids) (v.enterIn (phiIns hb.phis prev)).im env' env₁ := by
    refine hrel.enter (outs := []) (fun p hp x hx => ?_) (by simp) hget (fun k => by simp)
    simp only [phiIns, List.mem_filterMap, Option.map_eq_some_iff] at hp
    obtain ⟨φ, hφ, o, ho, rfl⟩ := hp
    exact hin.phiOps φ hφ (o, prev) (Steps.inc_mem ho) x hx
  obtain ⟨env₂, hx, hrel₂, hok⟩ := hopBody_sim (C := C) hp hbody hrel₁ fun s hs o ho x hx => hin.ops s hs o ho x hx
  exact ⟨env₁, env₂, he, hx, hrel₂, fun hv => hok (View.enterIn_ok hv _)⟩

/-- The input enters a hop block from `prev`, its phis taking their entries, and runs its statements, each computed by copies. -/
theorem hop_body (hP : hPre f = true) {C : CallRel (HLang cx I)} {pool : List HStmt} {env' env : HEnv} {st : H.State}
    (hp : CopiesOk cx I env' st pool) {prev h : Nat} {hb : HBlock} {v v' : View}
    (hblk : f.block? h = some hb) (hty : phisTyped (Ctx.of f f') hb.phis prev = true)
    (hbody : hopBody pool (v.enterIn (phiIns hb.phis prev)) hb.body = .ok v')
    (hi : DefinedH.BlockInv f cx.structs env (some prev) h) (hrel : ImgRel (· ∈ f.ids) v.im env' env) :
    ∃ env₁ env₂, (HLang cx I).enter env (some prev) hb = some env₁ ∧
      ExecBodyO (HLang cx I) C env₁ hb.body st (.cont env₂ st) ∧ ImgRel (· ∈ f.ids) v'.im env' env₂ ∧ (v.Ok → v'.Ok) :=
  hop_bodyW hP hp hblk hty hbody hi hrel

/-- Witness-parameterized `hop_step`. -/
theorem hop_stepW {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {C : CallRel (HLang cx I)} {pool : List HStmt}
    {env' env : HEnv} {st : H.State}
    (hp : CopiesOk cx I env' st pool) {kn : Operand → Option Fact}
    (hkn : ∀ o fact, kn o = some fact → fact.Holds st env' o) {prev h : Nat} {hb : HBlock} {v v' : View} {next : Nat}
    (hblk : f.block? h = some hb) (hty : phisTyped (Ctx.of f f') hb.phis prev = true)
    (hbody : hopBody pool (v.enterIn (phiIns hb.phis prev)) hb.body = .ok v')
    (hd : decideTerm v'.im kn hb.term = some next)
    (hi : DefinedH.BlockInvW f T cx.structs env (some prev) h) (hrel : ImgRel (· ∈ f.ids) v.im env' env) :
    ∃ env₂, OneBlock (HLang cx I) C f (env, some prev, h, st) (.next (env₂, some h, next, st)) ∧
      ImgRel (· ∈ f.ids) v'.im env' env₂ ∧ (v.Ok → v'.Ok) := by
  have hin := HFunc.blockIn (List.mem_of_find?_eq_some hblk)
  obtain ⟨env₁, env₂, he, hx, hrel₂, hok⟩ := hop_bodyW (C := C) hP hp hblk hty hbody hi hrel
  have ht : H.stepTerm I env₂ st hb.term = .goto next := decideTerm_sound hrel₂ hkn (fun o ho x hx => hin.term o ho x hx) hd
  exact ⟨env₂, .goto hblk he hx (by show hTRes st (H.stepTerm I env₂ st hb.term) = _; rw [ht]; rfl), hrel₂, hok⟩

/-- The input's hop block: entered from `prev`, its phis take their entries, its statements are computed by copies, and its
    branch goes where the facts decide. -/
theorem hop_step (hP : hPre f = true) {C : CallRel (HLang cx I)} {pool : List HStmt} {env' env : HEnv} {st : H.State}
    (hp : CopiesOk cx I env' st pool) {kn : Operand → Option Fact}
    (hkn : ∀ o fact, kn o = some fact → fact.Holds st env' o) {prev h : Nat} {hb : HBlock} {v v' : View} {next : Nat}
    (hblk : f.block? h = some hb) (hty : phisTyped (Ctx.of f f') hb.phis prev = true)
    (hbody : hopBody pool (v.enterIn (phiIns hb.phis prev)) hb.body = .ok v')
    (hd : decideTerm v'.im kn hb.term = some next)
    (hi : DefinedH.BlockInv f cx.structs env (some prev) h) (hrel : ImgRel (· ∈ f.ids) v.im env' env) :
    ∃ env₂, OneBlock (HLang cx I) C f (env, some prev, h, st) (.next (env₂, some h, next, st)) ∧
      ImgRel (· ∈ f.ids) v'.im env' env₂ ∧ (v.Ok → v'.Ok) :=
  hop_stepW hP hp hkn hblk hty hbody hd hi hrel

/-- Witness-parameterized `hopRun_sim`. -/
theorem hopRun_simW {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {C : CallRel (HLang cx I)} {pool : List HStmt}
    {env' : HEnv} {st : H.State}
    (hp : CopiesOk cx I env' st pool) {kn : Operand → Option Fact}
    (hkn : ∀ o fact, kn o = some fact → fact.Holds st env' o) {target : Nat} :
    ∀ (fuel prev h : Nat) (v : View) {last : Nat} {v' : View} {env : HEnv},
      hopRun (Ctx.of f f') pool kn target fuel prev h v = .ok (last, v') →
      DefinedH.BlockInvW f T cx.structs env (some prev) h → ImgRel (· ∈ f.ids) v.im env' env → v.Ok →
      ∃ envl, (∀ o, ExecBlocksO (HLang cx I) C f (envl, some last, target, st) o →
          ExecBlocksO (HLang cx I) C f (env, some prev, h, st) o) ∧
        ImgRel (· ∈ f.ids) v'.im env' envl ∧ v'.Ok ∧ DefinedH.BlockInvW f T cx.structs envl (some last) target
  | 0, _, _, _, _, _, _, h, _, _, _ => by simp [hopRun] at h
  | fuel + 1, prev, h, v, last, v', env, hr, hi, hrel, hok => by
    simp only [hopRun] at hr
    split at hr
    · cases hr
    rename_i hb hblk
    rw [Ctx.B_find] at hblk
    split at hr
    · cases hr
    rename_i hty
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hty
    split at hr
    · cases hr
    rename_i v₁ hbody
    split at hr
    · cases hr
    rename_i next hd
    obtain ⟨env₂, hx, hrel₂, hok₂⟩ := hop_stepW (C := C) hP hp hkn hblk hty hbody hd hi hrel
    have hi₂ := DefinedH.oneBlock_invW hP hi hx
    split at hr
    · rename_i heq
      simp only [Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have : next = target := by simpa using heq
      subst this
      exact ⟨env₂, fun o ho => .next hx ho, hrel₂, hok₂ hok, hi₂⟩
    · obtain ⟨envl, hfol, hrel', hok', hil⟩ := hopRun_simW hP hp hkn fuel h next v₁ hr hi₂ hrel₂ (hok₂ hok)
      exact ⟨envl, fun o ho => .next hx (hfol o ho), hrel', hok', hil⟩

/-- A threaded slot: from `h` entered from `prev`, the input runs the hops to `target`, entered from the last one; the images and
    the run's invariant hold there. -/
theorem hopRun_sim (hP : hPre f = true) {C : CallRel (HLang cx I)} {pool : List HStmt} {env' : HEnv} {st : H.State}
    (hp : CopiesOk cx I env' st pool) {kn : Operand → Option Fact}
    (hkn : ∀ o fact, kn o = some fact → fact.Holds st env' o) {target : Nat} :
    ∀ (fuel prev h : Nat) (v : View) {last : Nat} {v' : View} {env : HEnv},
      hopRun (Ctx.of f f') pool kn target fuel prev h v = .ok (last, v') →
      DefinedH.BlockInv f cx.structs env (some prev) h → ImgRel (· ∈ f.ids) v.im env' env → v.Ok →
      ∃ envl, (∀ o, ExecBlocksO (HLang cx I) C f (envl, some last, target, st) o →
          ExecBlocksO (HLang cx I) C f (env, some prev, h, st) o) ∧
        ImgRel (· ∈ f.ids) v'.im env' envl ∧ v'.Ok ∧ DefinedH.BlockInv f cx.structs envl (some last) target :=
  hopRun_simW hP hp hkn

end hop

/-! ## Terminators slot by slot -/

section term

variable {I : ExecutionEnv} {ids : Nat → Prop}

/-- The slot (by index, `termSlots`' order) the output's terminator takes: a `br` the first when its condition's word is not zero,
    else the second; nothing is said of the others. -/
def TakesSlot (env' : HEnv) (st : H.State) (t' : HTerm) (i : Nat) : Prop :=
  match t' with
  | .base (.br a _ _) => ∃ v, H.evalOp env' a = some v ∧ v.isScalar = true ∧ i = (if st.word v != 0 then 0 else 1)
  | _ => True

/-- The words of a `br_table`'s immediate keys. -/
def caseKeys (cs : List (Operand × Nat)) : List Nat := (immCases cs).map (·.1)

theorem immCases_snd : ∀ (cs : List (Operand × Nat)), allImm cs = true →
    (immCases cs).map (·.2) = cs.map (·.2)
  | [], _ => rfl
  | (o, t) :: cs, h => by
    simp only [allImm, List.all_cons, Bool.and_eq_true] at h
    cases o with
    | var => simp at h
    | imm b k => simp [immCases]; exact immCases_snd cs h.2

theorem immCases_zip (cs : List (Operand × Nat)) (h : allImm cs = true) :
    immCases cs = (caseKeys cs).zip (cs.map (·.2)) := by
  rw [caseKeys, ← immCases_snd cs h]
  exact (List.zip_unzip _).symm.trans (by simp [List.unzip_eq_map])

theorem caseKeys_eq {cs cs' : List (Operand × Nat)} (h : cs'.map (·.1) = cs.map (·.1)) : caseKeys cs' = caseKeys cs := by
  have key : ∀ l : List (Operand × Nat), caseKeys l = (l.map (·.1)).filterMap fun o => match o with
      | .imm _ k => some k
      | .var _ => none := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      rcases p with ⟨o, t⟩
      cases o <;> simp_all [caseKeys, immCases]
  rw [key, key, h]

theorem caseKeys_length {cs : List (Operand × Nat)} (h : allImm cs = true) :
    (caseKeys cs).length = cs.length := by
  have := congrArg List.length (immCases_snd cs h)
  simpa [caseKeys] using this

theorem find_zip (n : Nat) : ∀ (K T : List Nat), T.length = K.length →
    ((K.zip T).find? (·.1 == n)).map (·.2) = (K.findIdx? (· == n)).bind (T[·]?)
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | k :: K, t :: T, h => by
    simp only [List.zip_cons_cons, List.find?_cons, List.findIdx?_cons]
    by_cases hk : k = n
    · subst hk; simp
    · have : (k == n) = false := by simpa using hk
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      rw [find_zip n K T (by simpa using h)]
      cases K.findIdx? (· == n) <;> simp

theorem findIdx?_lt {α : Type} {p : α → Bool} : ∀ {l : List α} {j : Nat}, l.findIdx? p = some j → j < l.length
  | [], _, h => by simp at h
  | a :: l, j, h => by
    rw [List.findIdx?_cons] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp
    · obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using findIdx?_lt hj'

theorem zip_getElem? {α β : Type} : ∀ {A : List α} {B : List β} {j : Nat} {a : α} {b : β}, A[j]? = some a → B[j]? = some b →
    (A.zip B)[j]? = some (a, b)
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, 0, _, _, h₁, h₂ => by simp_all
  | _ :: A, _ :: B, j + 1, _, _, h₁, h₂ => by
    simp only [List.zip_cons_cons, List.getElem?_cons_succ] at h₁ h₂ ⊢
    exact zip_getElem? h₁ h₂

theorem HTerm.succs_mapOps (g : Operand → Operand) (t : HTerm) : (t.mapOps g).succs = t.succs := by
  cases t with
  | base t => cases t <;> simp [HTerm.mapOps, Term.mapOps, HTerm.succs, Term.succs]
  | _ => rfl

/-- The output's terminator went to `d'`: it took a live slot, whose input target the input's terminator goes to. -/
theorem termSlots_goto {im : Img} {t t' : HTerm} {slots : List (Nat × Nat)} (hs : termSlots true im t t' = some slots)
    {env' env : HEnv} {st : H.State} (hrel : ImgRel ids im env' env) (hids : ∀ o ∈ t.ops, ∀ x ∈ o.ids, ids x) {d' : Nat}
    (hg : H.stepTerm I env' st t' = .goto d') :
    ∃ i d, i ∈ liveIdx t' slots.length ∧ slots[i]? = some (d', d) ∧ H.stepTerm I env st t = .goto d ∧
      TakesSlot env' st t' i := by
  unfold termSlots at hs
  split at hs
  · -- jump
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [H.stepTerm, H.TRes.goto.injEq] at hg
    subst hg
    exact ⟨0, _, by simp [liveIdx], rfl, rfl, trivial⟩
  · -- br
    rename_i a nz z a' nz' z'
    simp only [Bool.not_true, Bool.false_or, opIn_iff] at hs
    split at hs
    · rename_i ha'
      simp only [Option.some.injEq] at hs
      subst hs
      have ha : ∀ x ∈ a.ids, ids x := hids a (by simp [HTerm.ops, Term.args])
      simp only [H.stepTerm] at hg
      split at hg
      · rename_i v hv
        split at hg
        · rename_i hsc
          simp only [H.TRes.goto.injEq] at hg
          have hin := evalOp_img hrel ha ha' hv
          refine ⟨if st.word v != 0 then 0 else 1, if st.word v != 0 then nz else z, ?_, ?_, ?_,
            ⟨v, hv, hsc, rfl⟩⟩
          · cases a' with
            | imm b k =>
              simp only [H.evalOp, Option.some.injEq] at hv
              subst hv
              simp [liveIdx, State.word, Val.word]
            | var m =>
              simp only [liveIdx, List.length_cons, List.length_nil, List.mem_range]
              split <;> omega
          · subst hg; split <;> rfl
          · simp [H.stepTerm, hin, hsc]
        · cases hg
      · cases hg
    · cases hs
  · -- br_table
    rename_i sc dflt cs sc' dflt' cs'
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, opIn_iff, decide_eq_true_eq, beq_iff_eq] at hs
    split at hs
    · rename_i hc
      obtain ⟨⟨⟨hsc', hkeys⟩, hdef⟩, hall⟩ := hc
      have hsl := (Option.some.inj hs).symm
      have ha : ∀ x ∈ sc.ids, ids x := hids sc (by simp [HTerm.ops, Term.args])
      have hall' : allImm cs' = true := by
        have : cs'.map (·.1) = cs.map (·.1) := hkeys
        simp only [allImm, List.all_eq_true] at hall ⊢
        intro p hp
        have hm : p.1 ∈ cs.map (·.1) := this ▸ List.mem_map_of_mem hp
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
        have := hall q hq
        rw [hqe] at this
        exact this
      have hw : ∀ b k, st.word (.int b k) = k := fun _ _ => rfl
      have hK := caseKeys_eq hkeys
      have hlen : cs'.length = cs.length := by simpa using congrArg List.length hkeys
      have hT' : (cs'.map (·.2)).length = (caseKeys cs).length := by
        rw [List.length_map, caseKeys_length hall, hlen]
      have hT : (cs.map (·.2)).length = (caseKeys cs).length := by rw [List.length_map, caseKeys_length hall]
      have hdl : dflt'.toList.length = dflt.toList.length := by
        cases dflt <;> cases dflt' <;> simp_all
      have hslen : slots.length = dflt.toList.length + (caseKeys cs).length := by
        rw [hsl]; simp [List.length_zip, hdl, hT', hT]
      simp only [H.stepTerm] at hg
      rw [cases_imm st.word hw env' cs' hall'] at hg
      cases hv : H.evalOp env' sc' with
      | none => rw [hv] at hg; simp at hg
      | some v =>
        rw [hv] at hg
        simp only at hg
        by_cases hsc : v.isScalar = true
        swap
        · simp [hsc] at hg
        simp only [hsc, ↓reduceIte] at hg
        have hin : H.evalOp env sc = some v := evalOp_img hrel ha hsc' hv
        rw [immCases_zip cs' hall', hK, find_zip _ _ _ hT'] at hg
        have hstep : ∀ r, ((((caseKeys cs).findIdx? (· == st.word v)).bind ((cs.map (·.2))[·]?)) <|> dflt) = r →
            H.stepTerm I env st (.base (.brTable sc dflt cs)) = match r with
              | some dest => .goto dest
              | none => .halt .ub := by
          intro r hr
          simp only [H.stepTerm, hin]
          rw [cases_imm st.word hw env cs hall]
          simp only [hsc, ↓reduceIte]
          rw [immCases_zip cs hall, find_zip _ _ _ hT, hr]
          cases r <;> rfl
        have hlive : ∀ i, (∀ b k, sc' = .imm b k → i ∈ liveIdx (.base (.brTable sc' dflt' cs')) slots.length) →
            i < slots.length → i ∈ liveIdx (.base (.brTable sc' dflt' cs')) slots.length := by
          intro i himm hi
          cases sc' with
          | imm b k => exact himm b k rfl
          | var m => simpa [liveIdx] using hi
        cases hj : (caseKeys cs).findIdx? (· == st.word v) with
        | some j =>
          have hjl : j < (caseKeys cs).length := findIdx?_lt hj
          have hT'j : (cs'.map (·.2))[j]? = some (cs'.map (·.2))[j] := List.getElem?_eq_getElem (hT' ▸ hjl)
          have hTj : (cs.map (·.2))[j]? = some (cs.map (·.2))[j] := List.getElem?_eq_getElem (hT ▸ hjl)
          rw [hj, Option.bind_some, hT'j] at hg
          have hg' : H.TRes.goto (cs'.map (·.2))[j] = .goto d' := hg
          have hinput' : H.stepTerm I env st (.base (.brTable sc dflt cs)) = .goto (cs.map (·.2))[j] :=
            hstep (some (cs.map (·.2))[j]) (by rw [hj, Option.bind_some, hTj]; rfl)
          simp only [H.TRes.goto.injEq] at hg'
          subst hg'
          refine ⟨dflt'.toList.length + j, _, hlive (dflt'.toList.length + j) (fun b k hb => ?_) (by omega), ?_, hinput',
            trivial⟩
          · cases hb
            simp only [H.evalOp, Option.some.injEq] at hv
            subst hv
            simp only [liveIdx, hall', ↓reduceIte]
            have : (immCases cs').map (·.1) = caseKeys cs := hK
            rw [this]
            simp only [State.word, Val.word] at hj
            rw [hj]
            simp
          · subst hsl
            rw [List.getElem?_append_right (by simp [List.length_zip, hdl])]
            simp only [List.length_zip, hdl, Nat.min_self, Nat.add_sub_cancel_left]
            exact zip_getElem? hT'j hTj
        | none =>
          rw [hj, Option.bind_none] at hg
          cases hd' : dflt' with
          | none => rw [hd'] at hg; cases hg
          | some x' =>
            rw [hd'] at hg hlive hsl
            have hg' : H.TRes.goto x' = .goto d' := hg
            simp only [H.TRes.goto.injEq] at hg'
            subst hg'
            obtain ⟨x, rfl⟩ : ∃ x, dflt = some x := by
              cases dflt with
              | none => rw [hd'] at hdef; simp at hdef
              | some x => exact ⟨x, rfl⟩
            have hinput' : H.stepTerm I env st (.base (.brTable sc (some x) cs)) = .goto x :=
              hstep (some x) (by rw [hj, Option.bind_none]; rfl)
            refine ⟨0, x, hlive 0 (fun b k hb => ?_) (by rw [hslen]; simp), ?_, hinput', trivial⟩
            · cases hb
              simp only [H.evalOp, Option.some.injEq] at hv
              subst hv
              simp only [liveIdx, hall', ↓reduceIte]
              have : (immCases cs').map (·.1) = caseKeys cs := hK
              rw [this]
              simp only [State.word, Val.word] at hj
              rw [hj]
              simp
            · subst hsl; simp
    · cases hs
  · -- no slot
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff] at hs
    split at hs
    · rename_i hc
      obtain ⟨hsucc, hm⟩ := hc
      simp only [matchTerm, Bool.and_eq_true, decide_eq_true_eq] at hm
      have := DefinedH.stepTerm_goto hg
      rw [hm.1, HTerm.succs_mapOps, hsucc] at this
      cases this
    · cases hs

/-- The output's terminator returned or halted: the input's terminator does the same. -/
theorem termSlots_end {im : Img} {t t' : HTerm} {slots : List (Nat × Nat)} (hs : termSlots true im t t' = some slots)
    {env' env : HEnv} {st : H.State} (hrel : ImgRel ids im env' env) (hids : ∀ o ∈ t.ops, ∀ x ∈ o.ids, ids x)
    {r : H.TRes} (hr : H.stepTerm I env' st t' = r) (hk : (∃ vs, r = .ret vs) ∨ ∃ o, r = .halt o) :
    H.stepTerm I env st t = r := by
  have hng : ∀ d, r ≠ .goto d := by rintro d rfl; rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  unfold termSlots at hs
  split at hs
  · simp [H.stepTerm] at hr; exact absurd hr.symm (hng _)
  · simp only [H.stepTerm] at hr
    split at hr
    · split at hr
      · exact absurd hr.symm (hng _)
      · subst hr; rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · subst hr; rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · rename_i sc dflt cs sc' dflt' cs'
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, opIn_iff, decide_eq_true_eq, beq_iff_eq] at hs
    split at hs
    · rename_i hc
      obtain ⟨⟨⟨hsc', hkeys⟩, hdef⟩, hall⟩ := hc
      have ha : ∀ x ∈ sc.ids, ids x := hids sc (by simp [HTerm.ops, Term.args])
      have hall' : allImm cs' = true := by
        have : cs'.map (·.1) = cs.map (·.1) := hkeys
        simp only [allImm, List.all_eq_true] at hall ⊢
        intro p hp
        have hm : p.1 ∈ cs.map (·.1) := this ▸ List.mem_map_of_mem hp
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
        have := hall q hq
        rw [hqe] at this
        exact this
      have hw : ∀ b k, st.word (.int b k) = k := fun _ _ => rfl
      have hK := caseKeys_eq hkeys
      have hlen : cs'.length = cs.length := by simpa using congrArg List.length hkeys
      have hT' : (cs'.map (·.2)).length = (caseKeys cs).length := by
        rw [List.length_map, caseKeys_length hall, hlen]
      have hT : (cs.map (·.2)).length = (caseKeys cs).length := by rw [List.length_map, caseKeys_length hall]
      simp only [H.stepTerm] at hr
      rw [cases_imm st.word hw env' cs' hall'] at hr
      cases hv : H.evalOp env' sc' with
      | none => rw [hv] at hr; subst hr; rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      | some v =>
        rw [hv] at hr
        simp only at hr
        by_cases hsc : v.isScalar = true
        swap
        · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hr; subst hr
          rcases hk with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        simp only [hsc, ↓reduceIte] at hr
        have hin : H.evalOp env sc = some v := evalOp_img hrel ha hsc' hv
        rw [immCases_zip cs' hall', hK, find_zip _ _ _ hT'] at hr
        simp only [H.stepTerm, hin]
        rw [cases_imm st.word hw env cs hall]
        simp only [hsc, ↓reduceIte]
        rw [immCases_zip cs hall, find_zip _ _ _ hT]
        cases hj : (caseKeys cs).findIdx? (· == st.word v) with
        | some j =>
          have hjl : j < (caseKeys cs).length := findIdx?_lt hj
          rw [hj, Option.bind_some, List.getElem?_eq_getElem (hT' ▸ hjl)] at hr
          exact absurd hr.symm (hng _)
        | none =>
          rw [hj, Option.bind_none] at hr
          cases hd' : dflt' with
          | some x' => rw [hd'] at hr; exact absurd hr.symm (hng _)
          | none =>
            have : dflt = none := by cases dflt with
              | none => rfl
              | some x => rw [hd'] at hdef; simp at hdef
            subst this
            rw [hd'] at hr
            rw [← hr]
            rfl
    · cases hs
  · simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff] at hs
    split at hs
    · rename_i hc
      obtain ⟨-, hm⟩ := hc
      simp only [matchTerm, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, opIn_iff] at hm
      obtain ⟨heq, hg⟩ := hm
      rw [heq] at hr
      rw [stepTerm_img hrel hg hids (by rw [hr]; rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl), hr]
    · cases hs

end term

/-! ## Edges -/

section edges

variable {cx : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}

theorem View.ofCorr_ok (c : Corr) : (View.ofCorr c).Ok := by
  intro k hk
  simp only [View.ofCorr, Img.ofMap_ofList, Corr.img] at hk ⊢
  rw [lookup_none_of_not_mem c k fun p hp hpk => hk (List.mem_map.mpr ⟨p, hp, hpk⟩)]
  rfl

theorem View.ofCorr_im (c : Corr) : (View.ofCorr c).im = c.img := Img.ofMap_ofList c

theorem View.enter_ok {v : View} (hv : v.Ok) (ins outs : List (Nat × Operand)) : (v.enter ins outs).Ok := by
  intro k hk
  simp only [View.enter, enterKeys, List.mem_append, List.mem_map, List.mem_filterMap, not_or, not_exists, not_and] at hk
  obtain ⟨⟨⟨hk₁, hk₂⟩, hk₃⟩, hk₄⟩ := hk
  simp only [View.enter, Img.enter]
  rw [lookup_none_of_not_mem ins k fun p hp hpk => hk₂ p hp hpk]
  simp only [hv k hk₁, enterImgs, keepBy, List.filter_cons, List.filter_nil]
  have hc : (outs.map (·.1)).contains k = false := by
    simp only [List.contains_eq_any_beq, List.any_map, List.any_eq_false, Function.comp_apply, beq_iff_eq]
    exact fun p hp hpk => hk₃ p hp hpk.symm
  have hf : (outs.filter fun p => opIn p.2 [.var k]) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp hpk
    rw [opIn_iff, List.mem_singleton] at hpk
    exact hk₄ p hp (by rw [hpk])
  simp only [hc, hf]
  simp

/-- The witness's images are among those of an edge, for every input name. -/
theorem corrLe_sound {c : Corr} {v : View} (h : corrLe (Ctx.of f f') c v = true) (hv : v.Ok) :
    Img.Le (· ∈ f.ids) c.img v.im := by
  intro k hk y hy
  simp only [corrLe, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', opIn_iff, Img.ofMap_ofList] at h
  by_cases hm : k ∈ c.map (·.1) ++ v.keys
  · rcases h k hm with h₁ | h₁
    · rw [(Ctx.isId_iff f f' k).mpr hk] at h₁; cases h₁
    · exact h₁ y hy
  · simp only [List.mem_append, not_or] at hm
    have hc : c.lookup k = none := lookup_none_of_not_mem c k fun p hp hpk => hm.1 (List.mem_map.mpr ⟨p, hp, hpk⟩)
    simp only [Corr.img, hc, Option.getD_none] at hy
    rw [hv k hm.2]
    exact hy

theorem phiIns_nodup {phis : List Phi} (h : (phis.map (·.dst)).Nodup) (p : Nat) : ((phiIns phis p).map (·.1)).Nodup := by
  refine List.Nodup.sublist ?_ h
  unfold phiIns
  induction phis with
  | nil => simp
  | cons φ phis ih =>
    simp only [List.filterMap_cons, List.map_cons]
    cases Steps.inc φ p with
    | none => exact (ih (List.Nodup.of_cons h)).cons _
    | some o => exact (ih (List.Nodup.of_cons h)).cons_cons _

/-- Witness-parameterized `edge_entry`. -/
theorem edge_entryW {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {W : NatMap Entry} {src : Nat} {e : Edge}
    (hok : edgeOk (Ctx.of f f') W src e = true) {env' env : HEnv}
    (hrel : ImgRel (· ∈ f.ids) e.view.im env' env) (hvok : e.view.Ok)
    (hi : DefinedH.BlockInvW f T cx.structs env (some e.pred) e.beta) :
    ∃ ent, W.find? e.dst = some ent ∧ ent.beta = e.beta ∧
      ∀ blk' env₁', f'.block? e.dst = some blk' → (HLang cx I).enter env' (some src) blk' = some env₁' →
        ∃ blk env₁, f.block? ent.beta = some blk ∧ (HLang cx I).enter env (some e.pred) blk = some env₁ ∧
          ImgRel (· ∈ f.ids) ent.corr.img env₁' env₁ := by
  unfold edgeOk at hok
  split at hok
  · rename_i ent tb' tb hW hB' hB
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hbeta, hty⟩, hnd'⟩, hle⟩ := hok
    rw [Ctx.B'_find] at hB'
    rw [Ctx.B_find] at hB
    refine ⟨ent, hW, hbeta, fun blk' env₁' hblk' he' => ?_⟩
    rw [hB'] at hblk'
    have htb : tb' = blk' := Option.some.inj hblk'
    rw [← htb] at he'
    obtain ⟨env₁, he, hget⟩ := enter_typedW (f' := f') (I := I) hP hi hB hty
    refine ⟨tb, env₁, hbeta ▸ hB, he, ?_⟩
    have hmem : tb ∈ f.blocks := List.mem_of_find?_eq_some hB
    have hin := HFunc.blockIn hmem
    have hrel₁ := hrel.enter (ins := phiIns tb.phis e.pred) (outs := phiIns tb'.phis src)
      (fun p hp x hx => by
        simp only [phiIns, List.mem_filterMap, Option.map_eq_some_iff] at hp
        obtain ⟨φ, hφ, o, ho, rfl⟩ := hp
        exact hin.phiOps φ hφ (o, e.pred) (Steps.inc_mem ho) x hx)
      (phiIns_nodup hnd' src) hget (enter_get he' hnd')
    exact hrel₁.mono (corrLe_sound hle (View.enter_ok hvok _ _))
  · cases hok

/-- A checked edge: entering its target from the output block `src` in the output, and from its last block in the input, gives
    the witness's images at the target. -/
theorem edge_entry (hP : hPre f = true) {W : NatMap Entry} {src : Nat} {e : Edge}
    (hok : edgeOk (Ctx.of f f') W src e = true) {env' env : HEnv}
    (hrel : ImgRel (· ∈ f.ids) e.view.im env' env) (hvok : e.view.Ok)
    (hi : DefinedH.BlockInv f cx.structs env (some e.pred) e.beta) :
    ∃ ent, W.find? e.dst = some ent ∧ ent.beta = e.beta ∧
      ∀ blk' env₁', f'.block? e.dst = some blk' → (HLang cx I).enter env' (some src) blk' = some env₁' →
        ∃ blk env₁, f.block? ent.beta = some blk ∧ (HLang cx I).enter env (some e.pred) blk = some env₁ ∧
          ImgRel (· ∈ f.ids) ent.corr.img env₁' env₁ :=
  edge_entryW hP hok hrel hvok hi

end edges

/-! ## What a run of an output block says -/

section run

variable {X : Ctx} {kb : BlockKb} {W : NatMap Entry} {pool : List HStmt} {t' : HTerm} {fpred : Nat} {v : View}

/-- Each live slot has its edge: direct, or threaded through a hop run. -/
theorem slotEdges_mem {slots : List (Nat × Nat)} :
    ∀ {is : List Nat} {es : List Edge}, slotEdges X kb W pool t' fpred v slots is = .ok es →
      ∀ i ∈ is, ∀ d' t, slots[i]? = some (d', t) →
        ∃ e ∈ es, e.dst = d' ∧ e.beta = betaOf X W d' t ∧
          ((e.beta = t ∧ e.pred = fpred ∧ e.view = v) ∨
            hopRun X pool (kb pool t' i) e.beta X.fuel fpred t v = .ok (e.pred, e.view))
  | [], _, _, i, hi, _, _, _ => by cases hi
  | j :: is, es, h, i, hi, d', t, hs => by
    simp only [slotEdges] at h
    split at h
    · cases h
    rename_i d₀ t₀ hj
    have hrest : ∀ {es'}, slotEdges X kb W pool t' fpred v slots is = .ok es' → ∀ i ∈ is, ∀ d' t, slots[i]? = some (d', t) →
        ∃ e ∈ es', e.dst = d' ∧ e.beta = betaOf X W d' t ∧
          ((e.beta = t ∧ e.pred = fpred ∧ e.view = v) ∨
            hopRun X pool (kb pool t' i) e.beta X.fuel fpred t v = .ok (e.pred, e.view)) :=
      fun h' => slotEdges_mem h'
    split at h
    · rename_i hbd
      cases hr : slotEdges X kb W pool t' fpred v slots is with
      | error _ => rw [hr] at h; cases h
      | ok es' =>
        rw [hr] at h
        simp only [Except.map, Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.mp hi with rfl | hi'
        · rw [hj] at hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
          exact ⟨_, List.mem_cons_self .., rfl, rfl, .inl ⟨by simpa using hbd, rfl, rfl⟩⟩
        · obtain ⟨e, he, h₁, h₂, h₃⟩ := hrest hr i hi' d' t hs
          exact ⟨e, List.mem_cons_of_mem _ he, h₁, h₂, h₃⟩
    · split at h
      · cases h
      rename_i last v' hhop
      cases hr : slotEdges X kb W pool t' fpred v slots is with
      | error _ => rw [hr] at h; cases h
      | ok es' =>
        rw [hr] at h
        simp only [Except.map, Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.mp hi with rfl | hi'
        · rw [hj] at hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
          exact ⟨_, List.mem_cons_self .., rfl, rfl, .inr hhop⟩
        · obtain ⟨e, he, h₁, h₂, h₃⟩ := hrest hr i hi' d' t hs
          exact ⟨e, List.mem_cons_of_mem _ he, h₁, h₂, h₃⟩

end run

/-! ## One output block -/

section block

variable {cx : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}

theorem mergeHop_spec {X : Ctx} {pool : List HStmt} {beta : Nat} {t₀ t' t : HTerm} {fpred : Nat} {v v' : View}
    (h : mergeHop X pool beta t₀ t' v = .ok (t, fpred, v')) :
    (t = t₀ ∧ fpred = beta ∧ v' = v) ∨
      ∃ hb, t₀ = .base (.jump fpred) ∧ X.B.find? fpred = some hb ∧ phisTyped X hb.phis beta = true ∧
        hopBody pool (v.enterIn (phiIns hb.phis beta)) hb.body = .ok v' ∧ t = hb.term := by
  unfold mergeHop at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .inl ⟨rfl, rfl, rfl⟩
  · rename_i hh _ _
    split at h
    · cases h
    rename_i hb hfind
    split at h
    · cases h
    rename_i hty
    split at h
    · cases h
    rename_i v₁ hbody
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .inr ⟨hb, rfl, hfind, by simpa using hty, hbody, rfl⟩
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .inl ⟨rfl, rfl, rfl⟩

theorem Img.same_empty (im : Img) : im.same (inSet .empty) = im := by
  funext k
  simp only [Img.same, inSet, Steps.NatMap.find?, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, keepBy]
  rw [List.filter_eq_self]
  intro y _
  cases y <;> rfl

/-- The images after the statements both run and the copies are their own outside the listed names and the copies'. -/
theorem view₂_ok (c : Corr) (seen : NatMap Unit) (pool : List HStmt) :
    (⟨((View.ofCorr c).im.same (inSet seen)).drop (inSet (setOf (poolDsts pool))),
      (View.ofCorr c).keys ++ poolDsts pool⟩ : View).Ok := by
  intro k hk
  simp only [List.mem_append, not_or] at hk
  have h₀ := View.ofCorr_ok c k hk.1
  simp only [Img.drop, Img.same, h₀]
  have hp : inSet (setOf (poolDsts pool)) k = false := by
    cases h : inSet (setOf (poolDsts pool)) k
    · rfl
    · exact absurd ((inSet_setOf _ _).mp h) hk.2
  split
  · simp [keepBy, hp]
  · rename_i hs
    simp [keepBy, hp, Bool.eq_false_iff.mpr hs]

/-- Witness-parameterized `AtTerm`: where the input is when the output's block reaches its terminator. -/
structure AtTermW (cx : H.Ctx) (I : ExecutionEnv) (f : HFunc) (T : Steps.DomTree) (C : CallRel (HLang cx I))
    (s : (HLang cx I).BState) (env' : HEnv) (st₁ : H.State) (pool : List HStmt) (t : HTerm) (fpred : Nat)
    (v : View) : Prop where
  copies : CopiesOk cx I env' st₁ pool
  ok : v.Ok
  pre : ∃ envF prevF stF blkF envE envC,
    (∀ o, ExecBlocksO (HLang cx I) C f (envF, prevF, fpred, stF) o → ExecBlocksO (HLang cx I) C f s o) ∧
    DefinedH.BlockInvW f T cx.structs envF prevF fpred ∧ f.block? fpred = some blkF ∧ blkF.term = t ∧
    (HLang cx I).enter envF prevF blkF = some envE ∧ ExecBodyO (HLang cx I) C envE blkF.body stF (.cont envC st₁) ∧
    ImgRel (· ∈ f.ids) v.im env' envC

/-- Where the input is when the output's block reaches its terminator, in the state `st₁`: in the block `fpred` (`β`, or the
    block a merged hop runs), entered and its statements run, with the images there; the blocks before it (`β`, for a merged hop)
    run from `s`. -/
abbrev AtTerm (cx : H.Ctx) (I : ExecutionEnv) (f : HFunc) (C : CallRel (HLang cx I)) (s : (HLang cx I).BState)
    (env' : HEnv) (st₁ : H.State) (pool : List HStmt) (t : HTerm) (fpred : Nat) (v : View) : Prop :=
  AtTermW cx I f f.dom C s env' st₁ pool t fpred v

/-- Witness-parameterized `tail_phase`. -/
theorem tail_phaseW {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {C : CallRel (HLang cx I)} {pool : List HStmt}
    {beta : Nat} {blk : HBlock}
    {t' t : HTerm} {fpred : Nat} {v₃ v₄ : View} (hm : mergeHop (Ctx.of f f') pool beta blk.term t' v₃ = .ok (t, fpred, v₄))
    (hblk : f.block? beta = some blk) {env prev : _} {st stA : H.State}
    (hinv : DefinedH.BlockInvW f T cx.structs env prev beta) {env₁ envA env' : HEnv}
    (he : (HLang cx I).enter env prev blk = some env₁) (hbA : ExecBodyO (HLang cx I) C env₁ blk.body st (.cont envA stA))
    (hcop : CopiesOk cx I env' stA pool) (hrel : ImgRel (· ∈ f.ids) v₃.im env' envA) (hok : v₃.Ok) :
    AtTermW cx I f T C (env, prev, beta, st) env' stA pool t fpred v₄ := by
  rcases mergeHop_spec hm with ⟨rfl, rfl, rfl⟩ | ⟨hb, hj, hfind, hty, hbody, rfl⟩
  · exact ⟨hcop, hok, env, prev, st, blk, env₁, envA, fun _ h => h, hinv, hblk, rfl, he, hbA, hrel⟩
  · rw [Ctx.B_find] at hfind
    have hone : OneBlock (HLang cx I) C f (env, prev, beta, st) (.next (envA, some beta, fpred, stA)) :=
      .goto hblk he hbA (by show hTRes stA (H.stepTerm I envA stA blk.term) = _; rw [hj]; rfl)
    have hi₂ := DefinedH.oneBlock_invW hP hinv hone
    obtain ⟨envE, envC, he₂, hx₂, hrel₂, hok₂⟩ := hop_bodyW (C := C) hP hcop hfind hty hbody hi₂ hrel
    exact ⟨hcop, hok₂ hok, envA, some beta, stA, hb, envE, envC, fun _ h => .next hone h, hi₂, hfind, rfl, he₂, hx₂,
      hrel₂⟩

/-- After the input's block `β` ran its statements: its terminator, or the merged hop's, is where the input stands. -/
theorem tail_phase (hP : hPre f = true) {C : CallRel (HLang cx I)} {pool : List HStmt} {beta : Nat} {blk : HBlock}
    {t' t : HTerm} {fpred : Nat} {v₃ v₄ : View} (hm : mergeHop (Ctx.of f f') pool beta blk.term t' v₃ = .ok (t, fpred, v₄))
    (hblk : f.block? beta = some blk) {env prev : _} {st stA : H.State}
    (hinv : DefinedH.BlockInv f cx.structs env prev beta) {env₁ envA env' : HEnv}
    (he : (HLang cx I).enter env prev blk = some env₁) (hbA : ExecBodyO (HLang cx I) C env₁ blk.body st (.cont envA stA))
    (hcop : CopiesOk cx I env' stA pool) (hrel : ImgRel (· ∈ f.ids) v₃.im env' envA) (hok : v₃.Ok) :
    AtTerm cx I f C (env, prev, beta, st) env' stA pool t fpred v₄ :=
  tail_phaseW hP hm hblk hinv he hbA hcop hrel hok

theorem walkSame_length {strict : Bool} {im : Img} : ∀ {seen seen' : NatMap Unit} {ss ss' : List HStmt},
    walkSame strict im seen ss ss' = .ok seen' → ss.length ≤ ss'.length
  | _, _, [], _, _ => by simp
  | _, _, _ :: _, [], h => by simp [walkSame] at h
  | _, _, _ :: ss, _ :: ss', h => by
    simp only [walkSame] at h
    split at h
    · cases h
    · simpa using walkSame_length h

/-- Witness-parameterized `body_phase`. -/
theorem body_phaseW {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {C' C : CallRel (HLang cx I)}
    (hC : CallLe (Rel.eqSub (HLang cx I)) C' C)
    {kb : BlockKb} {Wm : NatMap Entry} {b' : HBlock} {beta : Nat} {c : Corr} {es : List Edge}
    (hrun : runBlock (Ctx.of f f') kb true Wm b' beta c = .ok es)
    {env prev : _} {st : H.State} {blk : HBlock} (hblk : f.block? beta = some blk)
    (hinv : DefinedH.BlockInvW f T cx.structs env prev beta) {env₁ : HEnv}
    (he : (HLang cx I).enter env prev blk = some env₁) {env'₁ : HEnv}
    (hrel : ImgRel (· ∈ f.ids) c.img env'₁ env₁) {bo' : (HLang cx I).BO}
    (hbody : ExecBodyO (HLang cx I) C' env'₁ b'.body st bo') :
    (∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBlocksO (HLang cx I) C f (env, prev, beta, st) (.halt x)) ∨
      (∃ x, bo' = .halt x ∧ ExecBlocksO (HLang cx I) C f (env, prev, beta, st) (.halt x)) ∨
      ∃ env'₂ st₁ pool t fpred v₄ slots, bo' = .cont env'₂ st₁ ∧
        AtTermW cx I f T C (env, prev, beta, st) env'₂ st₁ pool t fpred v₄ ∧
        termSlots true v₄.im t b'.term = some slots ∧
        slotEdges (Ctx.of f f') kb Wm pool b'.term fpred v₄ slots (liveIdx b'.term slots.length) = .ok es := by
  have hin := HFunc.blockIn (List.mem_of_find?_eq_some hblk)
  have hids : ∀ s ∈ blk.body, ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∈ f.ids := fun s hs o ho x hx => hin.ops s hs o ho x hx
  have hrel₀ : ImgRel (· ∈ f.ids) ((View.ofCorr c).im.same (inSet .empty)) env'₁ env₁ := by
    rw [Img.same_empty, View.ofCorr_im]; exact hrel
  unfold runBlock at hrun
  rw [Ctx.B_find, hblk] at hrun
  simp only at hrun
  by_cases hsame : b'.id = beta
  · -- the block stands for itself: its statements are the input's, then the copies
    have hsb : (b'.id == beta) = true := by simp [hsame]
    simp only [hsb, ↓reduceIte] at hrun
    split at hrun
    · cases hrun
    rename_i seen hw
    split at hrun
    · cases hrun
    rename_i hpoolc
    have hpool : poolOk (b'.body.drop blk.body.length) = true := by simpa using hpoolc
    split at hrun
    · cases hrun
    rename_i t fpred v₄ hm
    split at hrun
    · cases hrun
    rename_i slots hts
    have hlen : (b'.body.take blk.body.length).length = blk.body.length := by
      have := walkSame_length hw
      simp only [List.length_take] at this ⊢
      omega
    rw [← List.take_append_drop blk.body.length b'.body] at hbody
    rcases ExecBodyO.split hbody with ⟨x, rfl, hx⟩ | ⟨envA', stA, hx₁, hx₂⟩
    · -- the output halts at a statement both run
      obtain ⟨b, hb, hbr⟩ := walkSame_sim hC hw hlen hids hrel₀ hx
      cases b with
      | cont _ _ => exact absurd hbr id
      | halt y =>
        have hdone : ExecBlocksO (HLang cx I) C f (env, prev, beta, st) (.halt y) := .done (.bodyHalt hblk he hb)
        rcases hbr with hx' | hx'
        · exact .inl ⟨y, hx', hdone⟩
        · cases hx'; exact .inr (.inl ⟨_, rfl, hdone⟩)
    · obtain ⟨b, hb, hbr⟩ := walkSame_sim hC hw hlen hids hrel₀ hx₁
      cases b with
      | halt y =>
        rcases hbr with hx' | hx'
        · exact .inl ⟨y, hx', .done (.bodyHalt hblk he hb)⟩
        · cases hx'
      | cont envA stA' =>
        obtain ⟨rfl, hrelA⟩ := hbr
        simp only [poolOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hpool
        obtain ⟨⟨hpure, hnd⟩, hstab⟩ := hpool
        obtain ⟨env'₂, rfl, hframe, hcop⟩ := pool_run hpure hnd hstab hx₂
        have hrel₂ := hrelA.drop (rb := inSet (setOf (poolDsts (b'.body.drop blk.body.length))))
          (env₁' := env'₂) fun m hm => hframe m fun hm' => by rw [(inSet_setOf _ _).mpr hm'] at hm; cases hm
        exact .inr (.inr ⟨env'₂, stA, _, t, fpred, v₄, slots, rfl,
          tail_phaseW hP hm hblk hinv he hb (fun s hs => ⟨hpure s hs, hcop s hs⟩) hrel₂ (view₂_ok c seen _), hts, hrun⟩)
  · -- a new block: copies only, and the input's statements computed by them
    have hsb : (b'.id == beta) = false := by simp [hsame]
    simp only [hsb, Bool.false_eq_true, ↓reduceIte, List.drop_zero] at hrun
    split at hrun
    · cases hrun
    rename_i hpoolc
    have hpool : poolOk b'.body = true := by simpa using hpoolc
    split at hrun
    · cases hrun
    rename_i v₃ hhb
    split at hrun
    · cases hrun
    rename_i t fpred v₄ hm
    split at hrun
    · cases hrun
    rename_i slots hts
    simp only [poolOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hpool
    obtain ⟨⟨hpure, hnd⟩, hstab⟩ := hpool
    obtain ⟨env'₂, rfl, hframe, hcop⟩ := pool_run hpure hnd hstab hbody
    have hcopies : CopiesOk cx I env'₂ st b'.body := fun s hs => ⟨hpure s hs, hcop s hs⟩
    have hrel₂ := hrel₀.drop (rb := inSet (setOf (poolDsts b'.body)))
      (env₁' := env'₂) fun m hm => hframe m fun hm' => by rw [(inSet_setOf _ _).mpr hm'] at hm; cases hm
    obtain ⟨envA, hbA, hrelA, hokA⟩ := hopBody_sim (C := C) hcopies hhb hrel₂ hids
    exact .inr (.inr ⟨env'₂, st, _, t, fpred, v₄, slots, rfl,
      tail_phaseW hP hm hblk hinv he hbA hcopies hrelA (hokA (view₂_ok c .empty _)), hts, hrun⟩)

/-- The statements of an output block and those the input runs for them: the input halts with an excuse, or as the output did, or
    both reach the terminator. -/
theorem body_phase (hP : hPre f = true) {C' C : CallRel (HLang cx I)} (hC : CallLe (Rel.eqSub (HLang cx I)) C' C)
    {kb : BlockKb} {Wm : NatMap Entry} {b' : HBlock} {beta : Nat} {c : Corr} {es : List Edge}
    (hrun : runBlock (Ctx.of f f') kb true Wm b' beta c = .ok es)
    {env prev : _} {st : H.State} {blk : HBlock} (hblk : f.block? beta = some blk)
    (hinv : DefinedH.BlockInv f cx.structs env prev beta) {env₁ : HEnv}
    (he : (HLang cx I).enter env prev blk = some env₁) {env'₁ : HEnv}
    (hrel : ImgRel (· ∈ f.ids) c.img env'₁ env₁) {bo' : (HLang cx I).BO}
    (hbody : ExecBodyO (HLang cx I) C' env'₁ b'.body st bo') :
    (∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBlocksO (HLang cx I) C f (env, prev, beta, st) (.halt x)) ∨
      (∃ x, bo' = .halt x ∧ ExecBlocksO (HLang cx I) C f (env, prev, beta, st) (.halt x)) ∨
      ∃ env'₂ st₁ pool t fpred v₄ slots, bo' = .cont env'₂ st₁ ∧
        AtTerm cx I f C (env, prev, beta, st) env'₂ st₁ pool t fpred v₄ ∧
        termSlots true v₄.im t b'.term = some slots ∧
        slotEdges (Ctx.of f f') kb Wm pool b'.term fpred v₄ slots (liveIdx b'.term slots.length) = .ok es :=
  body_phaseW hP hC hrun hblk hinv he hrel hbody

end block

/-! ## The simulation -/

section sim

variable {cx : H.Ctx} {I : ExecutionEnv} {f f' : HFunc} {kb : KB} {W : Witness}

/-- The block states the output's run enters, from its first block on some arguments, calls answered by `C'`. -/
def OutReach (cx : H.Ctx) (I : ExecutionEnv) (C' : CallRel (HLang cx I)) (f' : HFunc) (s : (HLang cx I).BState) : Prop :=
  ∃ e' args env₀ st₀, f'.blocks.head? = some e' ∧ H.bindVals cx.structs {} f'.params args = some env₀ ∧
    DefinedH.Reaches C' f' (env₀, none, e'.id, st₀) s

theorem OutReach.step {C' : CallRel (HLang cx I)} {f' : HFunc} {s t : (HLang cx I).BState} (h : OutReach cx I C' f' s)
    (h₁ : OneBlock (HLang cx I) C' f' s (.next t)) : OutReach cx I C' f' t := by
  obtain ⟨e', args, env₀, st₀, he, hp, hr⟩ := h
  exact ⟨e', args, env₀, st₀, he, hp, hr.step h₁⟩

/-- What makes a knowledge sound: each fact it gives of an output operand holds at the end of an output block, given a run of
    the output that enters the block and runs its statements, the copies' equations there and the slot its terminator takes. -/
def KbOk (kb : KB) : Prop :=
  ∀ (cx : H.Ctx) (I : ExecutionEnv) (C' : CallRel (HLang cx I)) (f' : HFunc) (s : (HLang cx I).BState) (blk' : HBlock)
    (envE' env' : HEnv) (st : H.State) (pool : List HStmt) (i : Nat),
    OutReach cx I C' f' s → f'.block? s.2.2.1 = some blk' → (HLang cx I).enter s.1 s.2.1 blk' = some envE' →
    ExecBodyO (HLang cx I) C' envE' blk'.body s.2.2.2 (.cont env' st) → CopiesOk cx I env' st pool →
    TakesSlot env' st blk'.term i → ∀ o fact, kb f' s.2.2.1 pool blk'.term i o = some fact → fact.Holds st env' o

theorem immKb_ok : KbOk immKb := by
  intro cx I C' f' s blk' envE' env' st pool i _ _ _ _ _ _ o fact h
  cases o with
  | var => simp [immKb] at h
  | imm b n =>
    simp only [immKb, Option.some.injEq] at h
    subst h
    exact ⟨.int b n, rfl, rfl, rfl⟩

/-- Witness-parameterized simulation relation `Q` using an explicit dominator tree `T`. -/
def QW (f : HFunc) (T : Steps.DomTree) (f' : HFunc) (W : Witness) (cx : H.Ctx) (I : ExecutionEnv)
    (C' : CallRel (HLang cx I)) (s' s : (HLang cx I).BState) : Prop :=
  OutReach cx I C' f' s' ∧ ∃ ent, (NatMap.ofList W).find? s'.2.2.1 = some ent ∧ s.2.2.1 = ent.beta ∧ s'.2.2.2 = s.2.2.2 ∧
    DefinedH.BlockInvW f T cx.structs s.1 s.2.1 s.2.2.1 ∧
    ∀ blk' env₁', f'.block? s'.2.2.1 = some blk' → (HLang cx I).enter s'.1 s'.2.1 blk' = some env₁' →
      ∃ blk env₁, f.block? ent.beta = some blk ∧ (HLang cx I).enter s.1 s.2.1 blk = some env₁ ∧
        ImgRel (· ∈ f.ids) ent.corr.img env₁' env₁

/-- The block states the simulation relates: the output entering a live block of the witness, a block state of its run, the
    input entering the block it stands for, in the same state, the input's run a run of `f`; and if the output enters its block,
    the input enters its own, and the witness's images there relate the two. -/
def Q (f f' : HFunc) (W : Witness) (cx : H.Ctx) (I : ExecutionEnv) (C' : CallRel (HLang cx I)) (s' s : (HLang cx I).BState) :
    Prop :=
  QW f f.dom f' W cx I C' s' s

/-- What `checkPairWithDom` says of a block of the witness. -/
theorem checkPairWithDom_block {T : Steps.DomTree} (h : checkPairWithDom kb T f f' W = true) {b : Nat} {ent : Entry}
    (hW : (NatMap.ofList W).find? b = some ent) :
    hPreWith f.skel T = true ∧ ∃ blk', f'.block? b = some blk' ∧ ∃ es,
      runBlock (Ctx.of f f') (kb f' b) true (NatMap.ofList W) blk' ent.beta ent.corr = .ok es ∧
      ∀ e ∈ es, edgeOk (Ctx.of f f') (NatMap.ofList W) b e = true := by
  simp only [checkPairWithDom, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨-, hP⟩, hall⟩ := h
  refine ⟨hP, ?_⟩
  rw [Steps.NatMap.find?_ofList] at hW
  have hb := hall (b, ent) (mem_of_lookup hW)
  simp only at hb
  split at hb
  · rename_i blk' hblk'
    rw [Ctx.B'_find] at hblk'
    split at hb
    · rename_i es hes
      exact ⟨blk', hblk', es, hes, fun e he => List.all_eq_true.mp hb e he⟩
    · cases hb
  · cases hb

/-- What the check says of a block of the witness. -/
theorem checkPair_block (h : checkPair kb f f' W = true) {b : Nat} {ent : Entry}
    (hW : (NatMap.ofList W).find? b = some ent) :
    hPre f = true ∧ ∃ blk', f'.block? b = some blk' ∧ ∃ es,
      runBlock (Ctx.of f f') (kb f' b) true (NatMap.ofList W) blk' ent.beta ent.corr = .ok es ∧
      ∀ e ∈ es, edgeOk (Ctx.of f f') (NatMap.ofList W) b e = true :=
  checkPairWithDom_block h hW

/-- Witness-parameterized `sim_step`. -/
theorem sim_stepW {T : Steps.DomTree} (hkb : KbOk kb) (h : checkPairWithDom kb T f f' W = true) {C' C : CallRel (HLang cx I)}
    (hC : CallLe (Rel.eqSub (HLang cx I)) C' C) :
    Sim (HLang cx I) C' C f' f (QW f T f' W cx I C') (fun o' o => o' = o) := by
  rintro ⟨env', prev', id', st'⟩ ⟨env, prev, b, st⟩ n' ⟨hreach, ent, hW, hb, hst, hinv, hentry⟩ hone
  simp only at hW hb hst hinv hentry
  subst hb; subst hst
  obtain ⟨hP, blk', hblk', es, hrun, hedges⟩ := checkPairWithDom_block h hW
  -- the output enters its block, the input its own
  have hstart : ∀ {b₀ env₁'}, hSyn.block? f' id' = some b₀ → (HLang cx I).enter env' prev' b₀ = some env₁' →
      b₀ = blk' ∧ ∃ blk env₁, f.block? ent.beta = some blk ∧ (HLang cx I).enter env prev blk = some env₁ ∧
        ImgRel (· ∈ f.ids) ent.corr.img env₁' env₁ := by
    intro b₀ env₁' hb₀ he
    have hb₀' : f'.block? id' = some b₀ := hb₀
    rw [hblk'] at hb₀'
    have e := Option.some.inj hb₀'
    subst e
    exact ⟨rfl, hentry _ env₁' hblk' he⟩
  -- the terminator stage, for a goto
  have hgoto : ∀ {env'₁ env'₂ st₁ pool t fpred v₄ slots d}, (HLang cx I).enter env' prev' blk' = some env'₁ →
      ExecBodyO (HLang cx I) C' env'₁ blk'.body st' (.cont env'₂ st₁) → OutReach cx I C' f' (env'₂, some id', d, st₁) →
      AtTermW cx I f T C (env, prev, ent.beta, st') env'₂ st₁ pool t fpred v₄ →
      termSlots true v₄.im t blk'.term = some slots →
      slotEdges (Ctx.of f f') (kb f' id') (NatMap.ofList W) pool blk'.term fpred v₄ slots (liveIdx blk'.term slots.length) =
        .ok es →
      H.stepTerm I env'₂ st₁ blk'.term = .goto d →
      ∃ t₁, QW f T f' W cx I C' (env'₂, some id', d, st₁) t₁ ∧
        ∀ o, ExecBlocksO (HLang cx I) C f t₁ o → ExecBlocksO (HLang cx I) C f (env, prev, ent.beta, st') o := by
    intro env'₁ env'₂ st₁ pool t fpred v₄ slots d hen hbo' hR hat hts hse hg
    obtain ⟨hcop, hok, envF, prevF, stF, blkF, envE, envC, hpre, hinvF, hblkF, rfl, heF, hbodyF, hrelC⟩ := hat
    have hinF := HFunc.blockIn (List.mem_of_find?_eq_some hblkF)
    obtain ⟨i, tgt, hi, hslot, hgT, htake⟩ := termSlots_goto hts hrelC (fun o ho x hx => hinF.term o ho x hx) hg
    obtain ⟨e, hes, hdst, hbeta, hdir | hthr⟩ := slotEdges_mem hse i hi d tgt hslot
    · obtain ⟨hbT, hpred, hview⟩ := hdir
      have hoF : OneBlock (HLang cx I) C f (envF, prevF, fpred, stF) (.next (envC, some fpred, tgt, st₁)) :=
        .goto hblkF heF hbodyF (by show hTRes st₁ (H.stepTerm I envC st₁ blkF.term) = _; rw [hgT]; rfl)
      have hiT := DefinedH.oneBlock_invW hP hinvF hoF
      rw [← hpred, ← hbT] at hiT
      obtain ⟨ent', hW', hbe', hent'⟩ := edge_entryW (cx := cx) (I := I) hP (hedges e hes) (hview ▸ hrelC)
        (hview ▸ hok) hiT
      refine ⟨(envC, some e.pred, e.beta, st₁), ⟨hR, ent', ?_, hbe'.symm, rfl, hiT, ?_⟩, fun o ho => hpre o (.next hoF ?_)⟩
      · simpa [hdst] using hW'
      · simpa [hdst] using hent'
      · rw [hpred, hbT] at ho; exact ho
    · have hoF : OneBlock (HLang cx I) C f (envF, prevF, fpred, stF) (.next (envC, some fpred, tgt, st₁)) :=
        .goto hblkF heF hbodyF (by show hTRes st₁ (H.stepTerm I envC st₁ blkF.term) = _; rw [hgT]; rfl)
      have hiT := DefinedH.oneBlock_invW hP hinvF hoF
      obtain ⟨envl, hfol, hrell, hokl, hil⟩ := hopRun_simW (C := C) hP hcop
        (hkb cx I C' f' (env', prev', id', st') blk' env'₁ env'₂ st₁ pool i hreach hblk' hen hbo' hcop htake) _ fpred tgt v₄ hthr
        hiT hrelC hok
      obtain ⟨ent', hW', hbe', hent'⟩ := edge_entryW (cx := cx) (I := I) hP (hedges e hes) hrell hokl hil
      refine ⟨(envl, some e.pred, e.beta, st₁), ⟨hR, ent', ?_, hbe'.symm, rfl, hil, ?_⟩,
        fun o ho => hpre o (.next hoF (hfol o ho))⟩
      · simpa [hdst] using hW'
      · simpa [hdst] using hent'
  -- the terminator stage, for a return or a halt
  have hend : ∀ {env'₂ st₁ pool t fpred v₄ slots r}, AtTermW cx I f T C (env, prev, ent.beta, st') env'₂ st₁ pool t fpred v₄ →
      termSlots true v₄.im t blk'.term = some slots → H.stepTerm I env'₂ st₁ blk'.term = r →
      ((∃ vs, r = .ret vs) ∨ ∃ o, r = .halt o) →
      ∃ fpred blkF envF prevF stF envE envC,
        (∀ o, ExecBlocksO (HLang cx I) C f (envF, prevF, fpred, stF) o →
          ExecBlocksO (HLang cx I) C f (env, prev, ent.beta, st') o) ∧
        f.block? fpred = some blkF ∧ (HLang cx I).enter envF prevF blkF = some envE ∧
        ExecBodyO (HLang cx I) C envE blkF.body stF (.cont envC st₁) ∧ H.stepTerm I envC st₁ blkF.term = r := by
    intro env'₂ st₁ pool t fpred v₄ slots r hat hts hr hk
    obtain ⟨hcop, hok, envF, prevF, stF, blkF, envE, envC, hpre, hinvF, hblkF, rfl, heF, hbodyF, hrelC⟩ := hat
    have hinF := HFunc.blockIn (List.mem_of_find?_eq_some hblkF)
    exact ⟨fpred, blkF, envF, prevF, stF, envE, envC, hpre, hblkF, heF, hbodyF,
      termSlots_end hts hrelC (fun o ho x hx => hinF.term o ho x hx) hr hk⟩
  cases hone with
  | goto hb₀ he hbody ht =>
    have hR := hreach.step (.goto hb₀ he hbody ht)
    obtain ⟨rfl, blk, env₁, hblk, he₁, hrel⟩ := hstart hb₀ he
    rcases body_phaseW hP hC hrun hblk hinv he₁ hrel hbody with
      ⟨x, hx, hxs⟩ | ⟨x, hx, _⟩ | ⟨env'₂, st₁, pool, t, fpred, v₄, slots, hbo, hat, hts, hse⟩
    · exact .inl ⟨x, hx, hxs⟩
    · cases hx
    · cases hbo
      obtain ⟨hg, rfl⟩ := hTRes_goto ht
      exact .inr (hgoto he hbody hR hat hts hse hg)
  | ret hb₀ he hbody ht =>
    obtain ⟨rfl, blk, env₁, hblk, he₁, hrel⟩ := hstart hb₀ he
    rcases body_phaseW hP hC hrun hblk hinv he₁ hrel hbody with
      ⟨x, hx, hxs⟩ | ⟨x, hx, _⟩ | ⟨env'₂, st₁, pool, t, fpred, v₄, slots, hbo, hat, hts, hse⟩
    · exact .inl ⟨x, hx, hxs⟩
    · cases hx
    · cases hbo
      obtain ⟨hr, rfl⟩ := hTRes_ret ht
      obtain ⟨fp, blkF, envF, prevF, stF, envE, envC, hpre, hblkF, heF, hbodyF, hin⟩ :=
        hend hat hts hr (.inl ⟨_, rfl⟩)
      exact .inr ⟨_, hpre _ (.done (.ret hblkF heF hbodyF
        (by show hTRes _ (H.stepTerm I envC _ blkF.term) = _; rw [hin]; rfl))), rfl⟩
  | halt hb₀ he hbody ht =>
    obtain ⟨rfl, blk, env₁, hblk, he₁, hrel⟩ := hstart hb₀ he
    rcases body_phaseW hP hC hrun hblk hinv he₁ hrel hbody with
      ⟨x, hx, hxs⟩ | ⟨x, hx, _⟩ | ⟨env'₂, st₁, pool, t, fpred, v₄, slots, hbo, hat, hts, hse⟩
    · exact .inl ⟨x, hx, hxs⟩
    · cases hx
    · cases hbo
      have hr := hTRes_halt ht
      obtain ⟨fp, blkF, envF, prevF, stF, envE, envC, hpre, hblkF, heF, hbodyF, hin⟩ :=
        hend hat hts hr (.inr ⟨_, rfl⟩)
      exact .inr ⟨_, hpre _ (.done (.halt hblkF heF hbodyF
        (by show hTRes _ (H.stepTerm I envC _ blkF.term) = _; rw [hin]; rfl))), rfl⟩
  | bodyHalt hb₀ he hbody =>
    obtain ⟨rfl, blk, env₁, hblk, he₁, hrel⟩ := hstart hb₀ he
    rcases body_phaseW hP hC hrun hblk hinv he₁ hrel hbody with
      ⟨x, hx, hxs⟩ | ⟨x, hx, hxs⟩ | ⟨env'₂, st₁, pool, t, fpred, v₄, slots, hbo, -⟩
    · exact .inl ⟨x, hx, hxs⟩
    · cases hx; exact .inr ⟨_, hxs, rfl⟩
    · cases hbo

/-- One output block is matched by the input: an excuse, its end, or a block state related again. -/
theorem sim_step (hkb : KbOk kb) (h : checkPair kb f f' W = true) {C' C : CallRel (HLang cx I)}
    (hC : CallLe (Rel.eqSub (HLang cx I)) C' C) :
    Sim (HLang cx I) C' C f' f (Q f f' W cx I C') (fun o' o => o' = o) :=
  sim_stepW hkb h hC

/-- Soundness of `checkPairWithDom`: a pair accepted with an explicit dominator tree `T` and a sound knowledge refines the input. -/
theorem checkPairWithDom_sound {T : Steps.DomTree} (hkb : KbOk kb) (h : checkPairWithDom kb T f f' W = true)
    (cx : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang cx I) (Rel.eqSub (HLang cx I)) f' f := by
  intro C C' hC ρ args' args st' st o' hargs hst hx
  obtain rfl := Rel.eqWith_vals hargs
  have hst' : st' = st := hst
  subst hst'
  obtain ⟨e', env, he', hp, hrun⟩ := hx
  have h₀ := h
  simp only [checkPairWithDom, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨⟨-, hpar⟩, hentry⟩, hP⟩, -⟩ := h₀
  have hhead' : f'.blocks.head? = some e' := he'
  cases hfh : f.blocks.head? with
  | none => rw [hfh, hhead'] at hentry; cases hentry
  | some e =>
    rw [hfh, hhead'] at hentry
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hentry
    obtain ⟨⟨hid, hphis⟩, hW⟩ := hentry
    have hp' : H.bindVals cx.structs {} f.params args' = some env := by
      have : H.bindVals cx.structs {} f'.params args' = some env := hp
      rwa [hpar] at this
    -- the first block of each is the block of its id
    have hfirst : ∀ (g : HFunc) (b : HBlock), g.blocks.head? = some b → g.block? b.id = some b := by
      intro g b hb
      cases hg : g.blocks with
      | nil => rw [hg] at hb; cases hb
      | cons b₁ bs => rw [hg] at hb; cases hb; simp [HFunc.block?, hg]
    have hQ : QW f T f' W cx I C' (env, none, e'.id, st') (env, none, e.id, st') := by
      refine ⟨⟨e', args', env, st', hhead', hp, .start⟩, ⟨e.id, []⟩, by rw [Steps.NatMap.find?_ofList]; exact hW, rfl, rfl,
        DefinedH.entry_invW hP hfh hp', fun blk' env₁' hblk' hen => ?_⟩
      have hblk'' : f'.block? e'.id = some blk' := hblk'
      rw [hfirst f' e' hhead'] at hblk''
      have hbe := Option.some.inj hblk''
      subst hbe
      refine ⟨e, env, hfirst f e hfh, ?_, ?_⟩
      · show (HLang cx I).enter env none e = some env
        simp only [Lang.enter, hSyn, hphis]
        simp [H.bindVals]
      · -- the output's entry block has no phi either: entering it from nowhere binds nothing
        have : env₁' = env := by
          have hen' : (e'.phis.mapM fun φ => none >>= Steps.inc φ >>= H.evalOp env) >>=
              (fun vals => H.bindVals cx.structs env (e'.phis.map fun φ => (φ.dst, φ.ty)) vals) = some env₁' := hen
          cases hps : e'.phis with
          | nil =>
            rw [hps] at hen'
            simpa [H.bindVals] using hen'.symm
          | cons φ ps =>
            rw [hps] at hen'
            simp at hen'
        subst this
        intro k _ y hy v hv
        simp only [Corr.img, List.lookup_nil, Option.getD_none, List.mem_singleton] at hy
        subst hy
        exact hv
    obtain ⟨o, ho, hor⟩ := (sim_stepW hkb h hC).run hrun (env, none, e.id, st') hQ
    refine ⟨o, ⟨e, env, hfh, hp', ho⟩, ?_⟩
    rcases hor with ⟨x, rfl, hx⟩ | rfl
    · exact .inl ⟨x, rfl, hx⟩
    · exact .inr (Rel.eqWith_fres_refl _)

/-- A pair the check accepts with a sound knowledge: the output refines the input, for any calls. -/
theorem checkPair_sound (hkb : KbOk kb) (h : checkPair kb f f' W = true) (cx : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang cx I) (Rel.eqSub (HLang cx I)) f' f :=
  checkPairWithDom_sound hkb h cx I

/-- The check of a function pair, with a sound knowledge: the output refines the input, for any calls. -/
theorem checkFunc_sound (hkb : KbOk kb) (h : checkFunc kb f f' = true) (cx : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang cx I) (Rel.eqSub (HLang cx I)) f' f := by
  unfold checkFunc at h
  split at h
  · exact checkPair_sound hkb h cx I
  · cases h

end sim

end Fe.Sonatina.Cfg.Hop
