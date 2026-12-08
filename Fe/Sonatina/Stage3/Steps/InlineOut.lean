import Fe.Sonatina.Stage3.Steps.InlineFacts

/-!
# The caller's own blocks after a site, against the caller's (`s4/inline`)

Outside the copied region the caller after a site runs the caller's own code with the call's results replaced by what
they stand for (`subst`), and the phis of the call block's successors take from the continuation what they took from the
call's block (`retarget`).  The environments are related by `OutEnv`: equal on the caller's ids (`keys`) other than the
results; a result that is not stable (its stand-in fresh), read through the substitution where the output has it, is the
input's result.  A stable result (standing for a value of the caller or an immediate, `L`) is read where the input's
invariant makes it its stand-in (`AliasGen.AliasPoint`): the input reads its operands as through `L`'s entries
(`read_agree`).  The input reads its operands where the output reads their substitutes, so the output's statement runs
as the input's in the environment `pullSub K sub e'` (the output's environment read through the substitution at the ids
`K` the statement reads: `pullSub_agree`), which binds less than the input's (`pullSub_le`): `stepInst_mono`,
`stepTerm_mono`.

- `outBody`: a run of the caller's statements, substituted, is matched by the input's run of them.
- `outEnter`: entering a block of the caller, with its phis retargeted and substituted.
- `outTerm`: its terminator.
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open OptFacts (IdRun InlineSite InlineShape)

/-! ## Bindings -/

/-- The environment `bindVals` gives, if it gives one. -/
def bindEnv (e : H.HEnv) (ds : List (Nat × Ty)) (vs : List H.Val) : H.HEnv :=
  (ds.zip vs).foldl (fun env (d, v) => env.insert d.1 v) e

/-- Binding succeeds whatever the environment: only the values and the types are checked. -/
theorem bindVals_any {structs : List (String × List Ty)} {e e₁ : H.HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (h : H.bindVals structs e ds vs = some e₁) (e₂ : H.HEnv) :
    e₁ = bindEnv e ds vs ∧ H.bindVals structs e₂ ds vs = some (bindEnv e₂ ds vs) := by
  unfold H.bindVals at h ⊢
  split at h
  · next hc => cases h; exact ⟨rfl, by rw [if_pos hc]; rfl⟩
  · cases h

theorem fold_insert_other (e : H.HEnv) :
    ∀ (l : List ((Nat × Ty) × H.Val)) (k : Nat), k ∉ l.map (·.1.1) →
      (l.foldl (fun env (d, v) => env.insert d.1 v) e)[k]? = e[k]?
  | [], _, _ => rfl
  | p :: l, k, hk => by
    rw [List.foldl_cons, fold_insert_other _ l k (fun h => hk (List.mem_cons_of_mem _ h)), insert_get]
    have : p.1.1 ≠ k := fun h => hk (h ▸ List.mem_cons_self ..)
    simp [this]

/-- A key the binding does not name keeps its value. -/
theorem bindEnv_other {e : H.HEnv} {ds : List (Nat × Ty)} {vs : List H.Val} {k : Nat} (hk : k ∉ ds.map (·.1)) :
    (bindEnv e ds vs)[k]? = e[k]? := by
  refine fold_insert_other e _ k fun h => hk ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact List.mem_map_of_mem (List.of_mem_zip hp).1

/-- Binding the same values at keys renamed by `m` (injective on the keys bound and `k`): the value at `m k` is the one at
    `k`, if `k` is bound or the environments agree there. -/
theorem fold_map_get (m : Nat → Nat) :
    ∀ (l : List ((Nat × Ty) × H.Val)) (e₁ e₂ : H.HEnv) (k : Nat), (∀ x ∈ l.map (·.1.1), m x = m k → x = k) →
      (k ∈ l.map (·.1.1) ∨ e₁[m k]? = e₂[k]?) →
      ((l.map fun p => ((m p.1.1, p.1.2), p.2)).foldl (fun env (d, v) => env.insert d.1 v) e₁)[m k]? =
        (l.foldl (fun env (d, v) => env.insert d.1 v) e₂)[k]?
  | [], _, _, _, _, h => by
    rcases h with h | h
    · cases h
    · exact h
  | p :: l, e₁, e₂, k, hm, h => by
    simp only [List.map_cons, List.foldl_cons]
    refine fold_map_get m l _ _ k (fun x hx => hm x (List.mem_cons_of_mem _ hx)) ?_
    by_cases hk : k ∈ l.map (·.1.1)
    · exact .inl hk
    · right
      rw [insert_get, insert_get]
      by_cases hpk : p.1.1 = k
      · subst hpk; simp
      · have : m p.1.1 ≠ m k := fun he => hpk (hm _ (List.mem_cons_self ..) he)
        rw [if_neg this, if_neg hpk]
        rcases h with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hpk
          · exact absurd h hk
        · exact h

/-- Binding the same values at keys renamed by an injective `m`: the value at `m k` of a bound key `k` is the one at `k`. -/
theorem bindEnv_map {e₁ e₂ : H.HEnv} {ds : List (Nat × Ty)} {vs : List H.Val} (hl : ds.length = vs.length)
    {m : Nat → Nat} (hm : ∀ x ∈ ds.map (·.1), ∀ y ∈ ds.map (·.1), m x = m y → x = y) {k : Nat}
    (hk : k ∈ ds.map (·.1)) :
    (bindEnv e₁ (ds.map fun d => (m d.1, d.2)) vs)[m k]? = (bindEnv e₂ ds vs)[k]? := by
  unfold bindEnv
  have hz : (ds.map fun d => (m d.1, d.2)).zip vs = (ds.zip vs).map fun p => ((m p.1.1, p.1.2), p.2) := by
    rw [List.zip_map_left]; rfl
  have hkeys : (ds.zip vs).map (fun x : (Nat × Ty) × H.Val => x.1.1) = ds.map (·.1) := by
    rw [show (fun x : (Nat × Ty) × H.Val => x.1.1) = (fun x : Nat × Ty => x.1) ∘ Prod.fst from rfl,
      ← List.map_map, List.map_fst_zip (by omega)]
  rw [hz]
  refine fold_map_get m _ e₁ e₂ k (fun x hx he => hm x (hkeys ▸ hx) k hk he) (.inl (hkeys ▸ hk))

/-- The same values bound at the same keys: a bound key has the same value whatever the environments were. -/
theorem bindEnv_same {e₁ e₂ : H.HEnv} {ds : List (Nat × Ty)} {vs : List H.Val} (hl : ds.length = vs.length) {k : Nat}
    (hk : k ∈ ds.map (·.1)) : (bindEnv e₁ ds vs)[k]? = (bindEnv e₂ ds vs)[k]? := by
  have := bindEnv_map (e₁ := e₁) (e₂ := e₂) hl (m := id) (fun x _ y _ h => h) hk
  simpa using this

/-- `bindVals` binds as many values as keys. -/
theorem bindVals_length {structs : List (String × List Ty)} {e e₁ : H.HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (h : H.bindVals structs e ds vs = some e₁) : ds.length = vs.length := by
  unfold H.bindVals at h
  split at h
  · next hc => simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
  · cases h

/-- An operand naming no bound key reads the same after the binding. -/
theorem evalOp_bindEnv_other {e : H.HEnv} {ds : List (Nat × Ty)} {vs : List H.Val} {o : Operand}
    (ho : ∀ x ∈ o.ids, x ∉ ds.map (·.1)) : H.evalOp (bindEnv e ds vs) o = H.evalOp e o := by
  cases o with
  | var x => exact bindEnv_other (ho x (by simp [Operand.ids]))
  | imm => rfl

/-! ## The substitution -/

/-- What the proofs need of `subst rs res`, `L` the results that stand for a value of the caller or an immediate (the stable
    results) with what they stand for: the caller's other ids and immediates are left alone; what another result stands
    for names no id of the caller but results; a stable result stands for its entry, which names ids of the caller that
    are no results. -/
structure SubOk (keys rs : List Nat) (L : List (Nat × Operand)) (sub : Operand → Operand) : Prop where
  var : ∀ y, y ∉ rs → sub (.var y) = .var y
  imm : ∀ n v, sub (.imm n v) = .imm n v
  res : ∀ r ∈ rs, L.lookup r = none → ∀ x ∈ (sub (.var r)).ids, x ∈ keys → x ∈ rs
  stable : ∀ r o, L.lookup r = some o → sub (.var r) = o ∧ ∀ x ∈ o.ids, x ∈ keys ∧ x ∉ rs

/-- The output's environment against the input's between the caller's own blocks: equal on the caller's ids other than
    the results; a result that is not stable, read through the substitution where the output has it, is the input's
    result.  (A stable result's stand-in is read where the input's invariant `AliasGen.AliasPoint` makes it the result.) -/
structure OutEnv (keys rs : List Nat) (L : List (Nat × Operand)) (sub : Operand → Operand) (e' e : H.HEnv) : Prop where
  eq : ∀ y ∈ keys, y ∉ rs → e'[y]? = e[y]?
  res : ∀ r ∈ rs, L.lookup r = none → ∀ v, H.evalOp e' (sub (.var r)) = some v → e[r]? = some v

/-- The output's environment read through the substitution, at the keys. -/
def pullSub (keys : List Nat) (sub : Operand → Operand) (e : H.HEnv) : H.HEnv :=
  keys.foldl (fun acc k => match H.evalOp e (sub (.var k)) with
    | some v => acc.insert k v
    | none => acc) {}

theorem pullSub_foldl_get (e : H.HEnv) (sub : Operand → Operand) :
    ∀ (keys : List Nat) (acc : H.HEnv) (k : Nat),
      (keys.foldl (fun acc k => match H.evalOp e (sub (.var k)) with
        | some v => acc.insert k v
        | none => acc) acc)[k]? =
        if k ∈ keys then (match H.evalOp e (sub (.var k)) with | some v => some v | none => acc[k]?)
        else acc[k]?
  | [], acc, k => by simp
  | k₀ :: keys, acc, k => by
    simp only [List.foldl_cons]
    rw [pullSub_foldl_get e sub keys _ k]
    by_cases hk : k = k₀
    · subst hk
      cases hv : H.evalOp e (sub (.var k)) with
      | none => simp
      | some v => by_cases hm : k ∈ keys <;> simp [hm]
    · by_cases hm : k ∈ keys
      · cases hv : H.evalOp e (sub (.var k)) with
        | none =>
          cases hv₀ : H.evalOp e (sub (.var k₀)) <;> simp [hm, hk, insert_get, Ne.symm hk]
        | some v => simp [hm]
      · cases hv₀ : H.evalOp e (sub (.var k₀)) <;> simp [hm, hk, insert_get, Ne.symm hk]

theorem pullSub_get (keys : List Nat) (sub : Operand → Operand) (e : H.HEnv) (k : Nat) :
    (pullSub keys sub e)[k]? = if k ∈ keys then H.evalOp e (sub (.var k)) else none := by
  unfold pullSub
  rw [pullSub_foldl_get]
  by_cases hk : k ∈ keys
  · rcases hv : H.evalOp e (sub (.var k)) with _ | v <;> simp [hk]
  · simp [hk]

variable {keys rs : List Nat} {L : List (Nat × Operand)} {sub : Operand → Operand}

/-- Reading an operand through the substitution is reading it in the pulled environment, at keys that hold its ids. -/
theorem pullSub_agree (hs : SubOk keys rs L sub) (e : H.HEnv) {K : List Nat} {o : Operand} (ho : ∀ x ∈ o.ids, x ∈ K) :
    H.evalOp e (sub o) = H.evalOp (pullSub K sub e) o := by
  cases o with
  | var x =>
    simp only [H.evalOp, pullSub_get, if_pos (ho x (by simp [Operand.ids]))]
  | imm n v => rw [hs.imm]; rfl

/-- The output reads an operand of the caller through the substitution as the input reads it, where the input reads it as
    it reads it through the stable results' entries. -/
theorem read_agree (hs : SubOk keys rs L sub) {e' e : H.HEnv} (he : OutEnv keys rs L sub e' e) {o : Operand}
    (ho : ∀ x ∈ o.ids, x ∈ keys) (hR : H.evalOp e (ImmFold.aliasOp L o) = H.evalOp e o) :
    ∀ v, H.evalOp e' (sub o) = some v → H.evalOp e o = some v := by
  intro v hv
  cases o with
  | imm n w => rw [hs.imm] at hv; exact hv
  | var x =>
    have hx : x ∈ keys := ho x (by simp [Operand.ids])
    cases hl : L.lookup x with
    | some t =>
      obtain ⟨hsub, ht⟩ := hs.stable x t hl
      rw [hsub] at hv
      have hagree : H.evalOp e' t = H.evalOp e t := by
        cases t with
        | imm => rfl
        | var y =>
          obtain ⟨hy, hyr⟩ := ht y (by simp [Operand.ids])
          exact he.eq y hy hyr
      rw [← hR]
      simp only [ImmFold.aliasOp, hl, Option.getD_some]
      rw [← hagree]; exact hv
    | none =>
      by_cases hr : x ∈ rs
      · exact he.res x hr hl v hv
      · rw [hs.var x hr] at hv
        simp only [H.evalOp] at hv ⊢
        rw [← he.eq x hx hr]; exact hv

/-- The output's environment pulled through the substitution at the ids of operands the input reads as through the
    entries binds less than the input's. -/
theorem pullSub_le (hs : SubOk keys rs L sub) {e' e : H.HEnv} (he : OutEnv keys rs L sub e' e) {os : List Operand}
    (hos : ∀ o ∈ os, ∀ x ∈ o.ids, x ∈ keys) (hR : ∀ o ∈ os, H.evalOp e (ImmFold.aliasOp L o) = H.evalOp e o) :
    ∀ (k : Nat) (v : H.Val), (pullSub (os.flatMap Operand.ids) sub e')[k]? = some v → e[k]? = some v := by
  intro k v hk
  rw [pullSub_get] at hk
  by_cases hm : k ∈ os.flatMap Operand.ids
  · rw [if_pos hm] at hk
    obtain ⟨o, ho, hko⟩ := List.mem_flatMap.mp hm
    have hov : o = .var k := by
      cases o with
      | imm => simp [Operand.ids] at hko
      | var y => simp only [Operand.ids, List.mem_singleton] at hko; rw [hko]
    subst hov
    exact read_agree hs he (hos _ ho) (hR _ ho) v hk
  · rw [if_neg hm] at hk; cases hk

/-- Binding values of the caller's statements (keys that are no results) on both sides keeps `OutEnv`. -/
theorem OutEnv.bind (hs : SubOk keys rs L sub) {e' e : H.HEnv} (he : OutEnv keys rs L sub e' e) {ds : List (Nat × Ty)}
    (hds : ∀ d ∈ ds, d.1 ∈ keys ∧ d.1 ∉ rs) {vs : List H.Val} (hl : ds.length = vs.length) :
    OutEnv keys rs L sub (bindEnv e' ds vs) (bindEnv e ds vs) := by
  refine ⟨fun y hy hr => ?_, fun r hr hl' v hv => ?_⟩
  · by_cases hd : y ∈ ds.map (·.1)
    · exact bindEnv_same hl hd
    · rw [bindEnv_other hd, bindEnv_other hd]; exact he.eq y hy hr
  · have hrd : r ∉ ds.map (·.1) := fun h => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      exact (hds d hd).2 hr
    rw [bindEnv_other hrd]
    rw [evalOp_bindEnv_other fun x hx hxd => ?_] at hv
    · exact he.res r hr hl' v hv
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hxd
      rcases Classical.em (d.1 ∈ keys) with hk | hk
      · exact (hds d hd).2 (hs.res r hr hl' d.1 hx hk)
      · exact hk (hds d hd).1

/-! ## The caller's statements, blocks and terminators -/

variable {cx : H.Ctx} {I : Ethereum.ExecutionEnv}

/-- A statement of the caller other than the call: it reads keys, and binds keys that are no results. -/
def StmtIn (keys rs : List Nat) (s : HStmt) : Prop :=
  (∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∈ keys) ∧ ∀ d ∈ s.dsts, d.1 ∈ keys ∧ d.1 ∉ rs

/-- How a run of the caller's statements ends against the output's: the input's excuse, the same halt, or both go on with
    the environments related and the input's invariant `P`. -/
def OutRes (keys rs : List Nat) (L : List (Nat × Operand)) (sub : Operand → Operand) (P : H.HEnv → Prop)
    (o' o : (HLang cx I).BO) : Prop :=
  (∃ x, o = .halt x ∧ (HLang cx I).Excuse x) ∨ (∃ x, o' = .halt x ∧ o = .halt x) ∨
    ∃ e₂' e₂ st₂, o' = .cont e₂' st₂ ∧ o = .cont e₂ st₂ ∧ OutEnv keys rs L sub e₂' e₂ ∧ P e₂

theorem call_mapOps {g : Operand → Operand} {s : HStmt} {n : String} {as : List Operand}
    (h : hSyn.call? (HStmt.mapOps g s) = some (n, as)) :
    ∃ as₀, s.inst = .base (.call n as₀) ∧ as = as₀.map g := by
  rcases s with ⟨ds, i⟩
  simp only [hSyn, HStmt.mapOps] at h
  cases i with
  | base i =>
    cases i <;> simp [HInst.mapOps, Inst.mapOps] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩
  | _ => simp [HInst.mapOps] at h

/-- The caller's statements, substituted, run as the input's from related environments.  `A k e`: the input's invariant
    before statement `k` (the first statement is `k₀`), under which it reads a statement's operands as through the
    stable results' entries (`hR`), and which binding a statement's results keeps (`hA`). -/
theorem outBody (hs : SubOk keys rs L sub) {C' C : CallRel (HLang cx I)} (hC : CallLe (Rel.eq (HLang cx I)) C' C)
    (A : Nat → H.HEnv → Prop) :
    ∀ {body : List HStmt} {k₀ : Nat}, (∀ s ∈ body, StmtIn keys rs s) →
      (∀ j s e, body[j]? = some s → A (k₀ + j) e →
        ∀ o ∈ s.inst.ops, H.evalOp e (ImmFold.aliasOp L o) = H.evalOp e o) →
      (∀ j s e e₁ vals, body[j]? = some s → A (k₀ + j) e → H.bindVals cx.structs e s.dsts vals = some e₁ →
        A (k₀ + j + 1) e₁) →
      ∀ {e' e : (HLang cx I).Env} {st : (HLang cx I).St} {o' : (HLang cx I).BO},
      A k₀ e → OutEnv keys rs L sub e' e → ExecBodyO (HLang cx I) C' e' (body.map (HStmt.mapOps sub)) st o' →
      ∃ o, ExecBodyO (HLang cx I) C e body st o ∧ OutRes keys rs L sub (A (k₀ + body.length)) o' o
  | [], k₀, _, _, _, e', e, st, o', hA₀, he, h => by
    generalize hl : ([] : List HStmt).map (HStmt.mapOps sub) = l at h
    cases h with
    | nil => exact ⟨_, .nil, .inr (.inr ⟨e', e, st, rfl, rfl, he, hA₀⟩)⟩
    | _ => simp at hl
  | s :: body, k₀, hin, hR, hA, e', e, st, o', hA₀, he, h => by
    have hs₀ : (s :: body)[0]? = some s := rfl
    have hle := pullSub_le hs he (hin s (List.mem_cons_self ..)).1 (hR 0 s e hs₀ hA₀)
    have hag : ∀ o ∈ s.inst.ops, H.evalOp e' (sub o) = H.evalOp (pullSub (s.inst.ops.flatMap Operand.ids) sub e') o :=
      fun o ho => pullSub_agree hs e' fun x hx => List.mem_flatMap.mpr ⟨o, ho, hx⟩
    have hin' : ∀ s' ∈ body, StmtIn keys rs s' := fun s' hs' => hin s' (List.mem_cons_of_mem _ hs')
    have hR' : ∀ j s' e, body[j]? = some s' → A (k₀ + 1 + j) e →
        ∀ o ∈ s'.inst.ops, H.evalOp e (ImmFold.aliasOp L o) = H.evalOp e o := fun j s' e hj hAj =>
      hR (j + 1) s' e hj (by rwa [show k₀ + (j + 1) = k₀ + 1 + j by omega])
    have hA' : ∀ j s' e e₁ vals, body[j]? = some s' → A (k₀ + 1 + j) e →
        H.bindVals cx.structs e s'.dsts vals = some e₁ → A (k₀ + 1 + j + 1) e₁ := fun j s' e e₁ vals hj hAj hb => by
      have := hA (j + 1) s' e e₁ vals hj (by rwa [show k₀ + (j + 1) = k₀ + 1 + j by omega]) hb
      rwa [show k₀ + (j + 1) + 1 = k₀ + 1 + j + 1 by omega] at this
    have hlen : k₀ + 1 + body.length = k₀ + (s :: body).length := by simp; omega
    generalize hl : (s :: body).map (HStmt.mapOps sub) = l at h
    cases h with
    | nil => simp at hl
    | step hst hb hr =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have hst' := hstep_mono hle (hstep_mapOps hag hst)
      have hl := bindVals_length hb
      obtain ⟨rfl, hb'⟩ := bindVals_any hb e
      obtain ⟨o, ho, hres⟩ := outBody hs hC A hin' hR' hA' (hA 0 s e _ _ hs₀ hA₀ hb')
        (he.bind hs (hin s (List.mem_cons_self ..)).2 hl) hr
      rw [hlen] at hres
      exact ⟨o, .step hst' hb' ho, hres⟩
    | halt hst =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨_, .halt (hstep_mono hle (hstep_mapOps hag hst)), .inr (.inl ⟨_, rfl, rfl⟩)⟩
    | call hcall ha hc hb hr =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨as₀, hi, rfl⟩ := call_mapOps hcall
      have hops : ∀ o ∈ as₀, H.evalOp e' (sub o) =
          H.evalOp (pullSub (s.inst.ops.flatMap Operand.ids) sub e') o :=
        fun o ho => hag o (by simp [hi, HInst.ops, Inst.args, ho])
      have ha' : as₀.mapM (H.evalOp e) = some _ :=
        mapM_mono hle ((mapM_agree _ _ sub as₀ hops).symm.trans ha)
      obtain ⟨oc, hoc, hr'⟩ := hC () _ _ _ _ _ _ (Rel.forall₂_eq _) rfl hc
      have hcall' : hSyn.call? s = some (_, as₀) := hSyn_call.mpr hi
      rcases Rel.eqWith_ref.1 hr' with ⟨x, rfl, hx⟩ | rfl
      · exact ⟨_, .callHalt hcall' ha' hoc, .inl ⟨x, rfl, hx⟩⟩
      · have hl := bindVals_length hb
        obtain ⟨rfl, hb'⟩ := bindVals_any hb e
        obtain ⟨o, ho, hres⟩ := outBody hs hC A hin' hR' hA' (hA 0 s e _ _ hs₀ hA₀ hb')
          (he.bind hs (hin s (List.mem_cons_self ..)).2 hl) hr
        rw [hlen] at hres
        exact ⟨o, .call hcall' ha' hoc hb' ho, hres⟩
    | callHalt hcall ha hc =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨as₀, hi, rfl⟩ := call_mapOps hcall
      have hops : ∀ o ∈ as₀, H.evalOp e' (sub o) =
          H.evalOp (pullSub (s.inst.ops.flatMap Operand.ids) sub e') o :=
        fun o ho => hag o (by simp [hi, HInst.ops, Inst.args, ho])
      have ha' : as₀.mapM (H.evalOp e) = some _ :=
        mapM_mono hle ((mapM_agree _ _ sub as₀ hops).symm.trans ha)
      obtain ⟨oc, hoc, hr'⟩ := hC () _ _ _ _ _ _ (Rel.forall₂_eq _) rfl hc
      have hcall' : hSyn.call? s = some (_, as₀) := hSyn_call.mpr hi
      rcases Rel.eqWith_ref.1 hr' with ⟨x, rfl, hx⟩ | rfl
      · exact ⟨_, .callHalt hcall' ha' hoc, .inl ⟨x, rfl, hx⟩⟩
      · exact ⟨_, .callHalt hcall' ha' hoc, .inr (.inl ⟨_, rfl, rfl⟩)⟩

/-- The caller's terminator, substituted, goes where the input's goes, or ends as it does. -/
theorem outTerm (hs : SubOk keys rs L sub) {t : HTerm} (ht : ∀ o ∈ t.ops, ∀ x ∈ o.ids, x ∈ keys) {e' e : H.HEnv}
    (he : OutEnv keys rs L sub e' e) (hR : ∀ o ∈ t.ops, H.evalOp e (ImmFold.aliasOp L o) = H.evalOp e o)
    {st : H.State} {r : TRes H.Val H.State H.Outcome}
    (h : hTRes st (H.stepTerm I e' st (t.mapOps sub)) = some r) : hTRes st (H.stepTerm I e st t) = some r := by
  rw [stepTerm_mapOps I st sub t fun o ho => pullSub_agree hs e' fun x hx => List.mem_flatMap.mpr ⟨o, ho, hx⟩] at h
  exact hterm_mono (pullSub_le hs he ht hR) h

/-! ## Entering a block whose phis are retargeted -/

/-- The phi's operand from `p'`, retargeted, is its operand from `p`: the same block (neither `b` nor `c`), or `c` for
    `b`; no incoming block is `c`. -/
theorem inc_retarget {b c : Nat} {φ : Phi} (hc : ∀ q ∈ φ.incoming, q.2 ≠ c) {p' p : Nat}
    (hp : (p' = p ∧ p ≠ b ∧ p ≠ c) ∨ (p' = c ∧ p = b)) : Steps.inc (retarget b c φ) p' = Steps.inc φ p := by
  unfold Steps.inc retarget
  simp only [List.find?_map, Option.map_map]
  have hf : List.find? ((fun x : Operand × Nat => x.2 == p') ∘ fun q => (q.1, if (q.2 == b) = true then c else q.2))
      φ.incoming = List.find? (fun x => x.2 == p) φ.incoming := by
    apply List.find?_congr
    intro q hq
    have hqc := hc q hq
    simp only [Function.comp_apply]
    rcases hp with ⟨rfl, hpb, hpc⟩ | ⟨rfl, rfl⟩
    · by_cases hqb : q.2 = b
      · simp [hqb, Ne.symm hpb, hpc.symm]
      · simp [hqb]
    · by_cases hqb : q.2 = p
      · simp [hqb]
      · simp [hqb, hqc]
  rw [hf]
  rfl

theorem inc_mapPhi (g : Operand → Operand) (φ : Phi) (p : Nat) :
    Steps.inc (mapPhi g φ) p = (Steps.inc φ p).map g := by
  unfold Steps.inc mapPhi
  simp only [find_mapPhi, Option.map_map]
  rfl

/-- A `mapM` that succeeds through `f` after `m` succeeds through `g`, where each element's `f` value is its `g` value. -/
theorem mapM_map_imp {α β γ : Type} (m : α → γ) (f : γ → Option β) (g : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, ∀ v, f (m a) = some v → g a = some v) → ∀ {vs : List β},
      (l.map m).mapM f = some vs → l.mapM g = some vs
  | [], _, vs, h => by simpa using h
  | a :: l, hl, vs, h => by
    rw [List.map_cons, List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs', hvs', h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    rw [List.mapM_cons, hl a (List.mem_cons_self ..) v hv,
      mapM_map_imp m f g l (fun a' ha' => hl a' (List.mem_cons_of_mem _ ha')) hvs']
    rfl

theorem map_if_retarget (sub : Operand → Operand) (b c : Nat) (retg : Bool) (l : List Phi) :
    (if retg then l.map (retarget b c) else l).map (mapPhi sub) =
      l.map fun φ => mapPhi sub (if retg then retarget b c φ else φ) := by
  cases retg <;> simp [List.map_map, Function.comp_def]

/-- Entering a block of the caller whose phis are retargeted (if `retg`) and substituted, from `prev'`, as the input
    enters it from `prev`: the same block, or `c` for `b` where `retg`. -/
theorem outEnter (hs : SubOk keys rs L sub) {B : HBlock} {c₀ : Nat}
    (hB : ∀ φ ∈ B.phis, φ.dst ∈ keys ∧ φ.dst ∉ rs ∧ (∀ q ∈ φ.incoming, (∀ x ∈ q.1.ids, x ∈ keys) ∧ q.2 ≠ c₀))
    {b : Nat} {retg : Bool} {prev' prev : Option Nat}
    (hprev : (prev' = prev ∧ ∀ p, prev = some p → p ≠ c₀ ∧ (retg = true → p ≠ b)) ∨
      (prev' = some c₀ ∧ prev = some b ∧ retg = true))
    {e' e e₁' : H.HEnv} (he : OutEnv keys rs L sub e' e)
    (hR : ∀ φ ∈ B.phis, ∀ q ∈ φ.incoming, prev = some q.2 → H.evalOp e (ImmFold.aliasOp L q.1) = H.evalOp e q.1)
    {blk' : HBlock} (hphis : blk'.phis = (if retg then B.phis.map (retarget b c₀) else B.phis).map (mapPhi sub))
    (h : (HLang cx I).enter e' prev' blk' = some e₁') :
    ∃ e₁, (HLang cx I).enter e prev B = some e₁ ∧ OutEnv keys rs L sub e₁' e₁ := by
  have hinc : ∀ φ ∈ B.phis, (prev' >>= Steps.inc (if retg then retarget b c₀ φ else φ)) = (prev >>= Steps.inc φ) := by
    intro φ hφ
    have hc : ∀ q ∈ φ.incoming, q.2 ≠ c₀ := fun q hq => ((hB φ hφ).2.2 q hq).2
    rcases hprev with ⟨hpe, hp⟩ | ⟨hp', hp, hr⟩
    · rw [hpe]
      cases prev with
      | none => rfl
      | some p =>
        obtain ⟨hpc, hpb⟩ := hp p rfl
        cases retg with
        | false => rfl
        | true => exact inc_retarget hc (.inl ⟨rfl, hpb rfl, hpc⟩)
    · rw [hp', hp, hr]
      exact inc_retarget hc (.inr ⟨rfl, rfl⟩)
  have hval : ∀ φ ∈ B.phis, ∀ v,
      (prev' >>= Steps.inc (mapPhi sub (if retg then retarget b c₀ φ else φ)) >>= H.evalOp e') = some v →
        (prev >>= Steps.inc φ >>= H.evalOp e) = some v := by
    intro φ hφ v hv
    have hi := hinc φ hφ
    cases hp' : prev' with
    | none => rw [hp'] at hv; cases hv
    | some p' =>
      rw [hp'] at hv hi
      simp only [Option.bind_eq_bind, Option.bind_some, inc_mapPhi] at hv hi
      cases ho : Steps.inc (if retg = true then retarget b c₀ φ else φ) p' with
      | none => rw [ho] at hv; cases hv
      | some o =>
        rw [ho] at hv hi
        simp only [Option.map_some, Option.bind_some] at hv
        cases hp : prev with
        | none => rw [hp] at hi; cases hi
        | some p =>
          rw [hp] at hi
          simp only [Option.bind_eq_bind, Option.bind_some] at hi ⊢
          rw [← hi]
          simp only [Option.bind_some]
          have hmem := Steps.inc_mem hi.symm
          exact read_agree hs he ((hB φ hφ).2.2 _ hmem).1 (hR φ hφ _ hmem hp) v hv
  unfold Lang.enter at h ⊢
  simp only [hSyn] at h ⊢
  rw [hphis, map_if_retarget] at h
  obtain ⟨vals, hvals, hbind⟩ := Option.bind_eq_some_iff.mp h
  have hvals' := mapM_map_imp _ _ _ B.phis hval hvals
  have hds : ((B.phis.map fun φ => mapPhi sub (if retg then retarget b c₀ φ else φ)).map fun φ => (φ.dst, φ.ty)) =
      B.phis.map fun φ => (φ.dst, φ.ty) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro φ _
    cases retg <;> rfl
  rw [hds] at hbind
  have hl := bindVals_length hbind
  obtain ⟨rfl, hb'⟩ := bindVals_any hbind e
  refine ⟨_, by rw [hvals']; exact hb', he.bind hs (fun d hd => ?_) hl⟩
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
  exact ⟨(hB φ hφ).1, (hB φ hφ).2.1⟩

end Fe.Sonatina.Stage3.Place.Inline
