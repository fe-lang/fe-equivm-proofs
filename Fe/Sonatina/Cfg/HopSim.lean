import Fe.Sonatina.Cfg.HopCheck

/-!
# The simulation of a block duplication (`s4/passes/DESIGN-CFG.md` §3, tip T3)

`checkFunc_sound`: a pair `Cfg.Hop.checkFunc kb` accepts, with a sound knowledge `kb` (`KbOk`), is a `FuncSim` of the input by the
output at `Rel.eqSub`.  The relation of block states (`Q`) relates the output entering a live block `b'` of the witness to the
input entering the block `b'` stands for: the same state, the input's run a run of `f` (`DefinedH.BlockInv`), and the entry
property: if the output enters `b'`, the input enters its block, and the witness's images at `b'` relate the two environments
(`ImgRel`).  One output block is matched by the input's block, the hops it runs after it, and the target's entry:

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

end Fe.Sonatina.Cfg.Hop
