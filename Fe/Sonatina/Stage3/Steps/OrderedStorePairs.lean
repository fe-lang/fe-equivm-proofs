import Fe.Sonatina.Cfg.AddFresh
import Fe.Sonatina.Stage3.Steps.OrderedStorePairsCheck
import Fe.Sonatina.Stage3.Steps.PairStep

/-!
# Ordered store pairs (`ordered_store_pairs`, sidecar version 17): soundness

Proves that `OrderedStorePairs.checkFunc` is a sound function simulation (`FuncSim` at `Rel.eqSub`),
using a two-mode simulation relation:

* **Synced**: at any non-join block `b`, `(e', prev, b, st)` and `(e, prev, b, st)` have
  `AddFresh.Ext f e' e` and identical state. Entering an arm block `arm` of a diamond (`phis = []`,
  `body = []`, `term = jump join` in `f'`) takes 0 blocks in `f` and transitions to **Deferred**.
* **Deferred**: at `(e', some arm, join, st)` in `f'` and `(e, p, arm, st)` in `f`, entering `join'`
  evaluates `join.phis ++ newPhis` and executes the `k` sunk `mstore`s. Each sunk store evaluates the
  exact same address and value as the corresponding store in `arm.body`. If any sunk store halts, `f`
  halts identically in 1 block (`arm`); otherwise `f` runs `arm` (performing the `k` stores and
  jumping to `join`) and then runs `join`, matching `f'` in 2 blocks and returning to **Synced** (or
  halting/returning identically).
-/

namespace Fe.Sonatina.Stage3.Place.OrderedStorePairs

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AddFresh

/-! ## Helper lemmas -/

private theorem added_refl {α : Type} {P : α → Prop} : ∀ l : List α, Added P l l
  | [] => .nil
  | _ :: xs => .keep (added_refl xs)

private theorem added_append_right {α : Type} {P : α → Prop} :
    ∀ (l₁ l₂ : List α), (∀ a ∈ l₂, P a) → Added P l₁ (l₁ ++ l₂)
  | [], [], _ => .nil
  | [], a :: l₂, h =>
      .add (h a (List.mem_cons_self ..))
        (added_append_right [] l₂ fun b hb => h b (List.mem_cons_of_mem _ hb))
  | a :: l₁, l₂, h => .keep (added_append_right l₁ l₂ h)

private theorem foldl_insert_other {env : HEnv} :
    ∀ (ps : List ((Nat × Ty) × H.Val)) (k : Nat),
      (∀ p ∈ ps, p.1.1 ≠ k) →
      (ps.foldl (fun e (d, v) => e.insert d.1 v) env)[k]? = env[k]?
  | [], _, _ => rfl
  | ((d, t), v) :: ps, k, h => by
    simp only [List.foldl_cons]
    rw [foldl_insert_other ps k (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    have hne : d ≠ k := h ((d, t), v) (List.mem_cons_self ..)
    rw [Cfg.insert_get]
    simp [hne]

private theorem foldl_insert_mem {env : HEnv} :
    ∀ (ps : List ((Nat × Ty) × H.Val)) (k : Nat) (t : Ty) (v : H.Val),
      (ps.map (·.1.1)).Nodup → ((k, t), v) ∈ ps →
      (ps.foldl (fun e (d, v) => e.insert d.1 v) env)[k]? = some v
  | [], _, _, _, _, hm => nomatch hm
  | ((d, t'), v') :: ps, k, t, v, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with heq | hm
    · cases heq
      rw [foldl_insert_other ps d (fun p hp hpk => hnd.1 (hpk ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))]
      rw [Cfg.insert_get]; simp
    · exact foldl_insert_mem ps k t v hnd.2 hm

private theorem mapM_zip_mem {α β : Type} {F : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM F = some ys →
      ∀ x ∈ xs, ∃ y, F x = some y ∧ (x, y) ∈ xs.zip ys
  | [], _, h, _, hx => nomatch hx
  | a :: xs, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    rcases ha : F a with _ | b
    · rw [ha] at h; simp at h
    rcases hr : xs.mapM F with _ | bs
    · rw [ha, hr] at h; simp at h
    rw [ha, hr] at h
    have hys : b :: bs = ys := by simpa [Option.bind] using h
    subst hys
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, ha, List.mem_cons_self ..⟩
    · obtain ⟨y, hy, hmem⟩ := mapM_zip_mem hr x hx
      exact ⟨y, hy, List.mem_cons_of_mem _ hmem⟩

private def phiValOf (env : HEnv) (prev : Option Nat) (phi : Phi) : Option H.Val := do
  let p ← prev
  let (o, _) ← phi.incoming.find? (·.2 == p)
  H.evalOp env o

private theorem enter_eq_phiValOf (structs : List (String × List Ty)) (env : HEnv)
    (prev : Option Nat) (b : HBlock) :
    H.enter structs env prev b =
      (b.phis.mapM (phiValOf env prev)).bind fun vals =>
        H.bindVals structs env (b.phis.map fun phi => (phi.dst, phi.ty)) vals := rfl

private theorem enter_lookup_phi {structs : List (String × List Ty)} {env env₁ : HEnv}
    {prev : Nat} {b : HBlock} (hnd : (b.phis.map (·.dst)).Nodup)
    (he : H.enter structs env (some prev) b = some env₁)
    {φ : Phi} (hφ : φ ∈ b.phis) :
    ∃ o v, phiInc φ prev = some o ∧ H.evalOp env o = some v ∧ env₁[φ.dst]? = some v := by
  rw [enter_eq_phiValOf] at he
  rcases hvals : b.phis.mapM (phiValOf env (some prev)) with _ | vals
  · rw [hvals] at he; simp at he
  rw [hvals] at he
  simp only [Option.bind_some] at he
  unfold H.bindVals at he
  split at he
  · next hcond =>
    cases he
    obtain ⟨v, hv, hmem⟩ := mapM_zip_mem hvals φ hφ
    simp only [phiValOf, Option.bind_eq_bind, Option.bind_some] at hv
    rcases hinc : φ.incoming.find? (·.2 == prev) with _ | ⟨o, p⟩
    · simp [hinc] at hv
    simp only [hinc, Option.bind_some] at hv
    have hzip : ((φ.dst, φ.ty), v) ∈ (b.phis.map fun phi => (phi.dst, phi.ty)).zip vals := by
      have : ∀ {xs : List Phi} {ys : List H.Val}, (φ, v) ∈ xs.zip ys →
          ((φ.dst, φ.ty), v) ∈ (xs.map fun phi => (phi.dst, phi.ty)).zip ys := by
        intro xs ys h
        induction xs generalizing ys with
        | nil => cases h
        | cons x xs ih =>
          cases ys with
          | nil => cases h
          | cons y ys =>
            rcases List.mem_cons.mp h with heq | h
            · cases heq; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih h)
      exact this hmem
    have hnd' : (((b.phis.map fun phi => (phi.dst, phi.ty)).zip vals).map (·.1.1)).Nodup := by
      have hlen : (b.phis.map fun phi => (phi.dst, phi.ty)).length = vals.length := by
        simpa using (Bool.and_eq_true_iff.mp hcond).1
      have hmap : (((b.phis.map fun phi => (phi.dst, phi.ty)).zip vals).map (·.1.1)) =
          b.phis.map (·.dst) := by
        have h1 : (((b.phis.map fun phi => (phi.dst, phi.ty)).zip vals).map (·.1.1)) =
            (((b.phis.map fun phi => (phi.dst, phi.ty)).zip vals).map Prod.fst).map Prod.fst := by
          rw [List.map_map]; rfl
        rw [h1, List.map_fst_zip (by omega), List.map_map]
        rfl
      rw [hmap]; exact hnd
    refine ⟨o, v, ?_, hv, foldl_insert_mem _ φ.dst φ.ty v hnd' hzip⟩
    simp [phiInc, hinc]
  · cases he

private theorem enter_lookup_other {structs : List (String × List Ty)} {env env₁ : HEnv}
    {prev : Option Nat} {b : HBlock} (he : H.enter structs env prev b = some env₁)
    {k : Nat} (hk : ∀ φ ∈ b.phis, φ.dst ≠ k) :
    env₁[k]? = env[k]? := by
  rw [enter_eq_phiValOf] at he
  rcases hvals : b.phis.mapM (phiValOf env prev) with _ | vals
  · rw [hvals] at he; simp at he
  rw [hvals] at he
  simp only [Option.bind_some] at he
  unfold H.bindVals at he
  split at he
  · cases he
    apply foldl_insert_other
    intro p hp
    have h1 := List.of_mem_zip hp
    obtain ⟨φ, hφ, heq⟩ := List.mem_map.mp h1.1
    rw [← heq]
    exact hk φ hφ
  · cases he

private theorem evalOp_enter_other {structs : List (String × List Ty)} {env env₁ : HEnv}
    {prev : Option Nat} {b : HBlock} (he : H.enter structs env prev b = some env₁)
    {o : Operand} (ho : ∀ x ∈ o.ids, ∀ φ ∈ b.phis, φ.dst ≠ x) :
    H.evalOp env₁ o = H.evalOp env o := by
  cases o with
  | imm => rfl
  | var x => exact enter_lookup_other he (ho x (List.mem_cons_self ..))

/-- If `mstore` evaluates the same address and value operands in `(e', sJ)` and `(e, sArm)`,
    then `HStep` agrees identically. -/
private theorem hstep_mstore_eq {c : H.Ctx} {I : ExecutionEnv} {e' e : HEnv} {st : H.State}
    {addr v' v : Operand} {ty : Ty} {res : SRes H.Val H.State H.Outcome}
    (ha : H.evalOp e' addr = H.evalOp e addr) (hv : H.evalOp e' v' = H.evalOp e v)
    (hs : HStep c I e' st ⟨[], .base (.mstore addr v' ty)⟩ res) :
    HStep c I e st ⟨[], .base (.mstore addr v ty)⟩ res := by
  have hsi : H.stepInst c I e' st (.base (.mstore addr v' ty)) =
      H.stepInst c I e st (.base (.mstore addr v ty)) := by
    simp only [H.stepInst, ha, hv]
  cases hs with
  | ok h => exact .ok (hsi ▸ h)
  | exit h => exact .exit (hsi ▸ h)
  | ub h => exact .ub (hsi ▸ h)
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs

/-- Split `ExecBodyO` on `l₁ ++ l₂` into either halting in `l₁` or continuing into `l₂`. -/
private theorem execBody_append_split {L : Lang hSyn} {C : CallRel L} :
    ∀ {l₁ l₂ : List HStmt} {env : L.Env} {st : L.St} {o : L.BO},
      ExecBodyO L C env (l₁ ++ l₂) st o →
      (∃ x, o = .halt x ∧ ExecBodyO L C env l₁ st (.halt x)) ∨
        ∃ env₁ st₁, ExecBodyO L C env l₁ st (.cont env₁ st₁) ∧ ExecBodyO L C env₁ l₂ st₁ o
  | [], _, _, _, _, h => .inr ⟨_, _, .nil, h⟩
  | s :: l₁, l₂, env, st, o, h => by
    cases h with
    | step hs hb hr =>
      rcases execBody_append_split hr with ⟨x, rfl, h1⟩ | ⟨e₁, st₁, h1, h2⟩
      · exact .inl ⟨x, rfl, .step hs hb h1⟩
      · exact .inr ⟨e₁, st₁, .step hs hb h1, h2⟩
    | halt hs => exact .inl ⟨_, rfl, .halt hs⟩
    | call hcall ha hc hb hr =>
      rcases execBody_append_split hr with ⟨x, rfl, h1⟩ | ⟨e₁, st₁, h1, h2⟩
      · exact .inl ⟨x, rfl, .call hcall ha hc hb h1⟩
      · exact .inr ⟨e₁, st₁, .call hcall ha hc hb h1, h2⟩
    | callHalt hcall ha hc => exact .inl ⟨_, rfl, .callHalt hcall ha hc⟩

/-- Match a list of sunk `mstore`s `sJ` in `e₁'` against the arm's `mstore`s `sArm` in `e`. -/
private theorem execBody_stores_match {c : H.Ctx} {I : ExecutionEnv} {C' C : CallRel (HLang c I)}
    {e₁' e : HEnv} :
    ∀ {sArm sJ : List HStmt}, sArm.length = sJ.length →
      (∀ p ∈ sArm.zip sJ, ∃ addr vA vJ ty,
        p.1 = ⟨[], .base (.mstore addr vA ty)⟩ ∧
        p.2 = ⟨[], .base (.mstore addr (.var vJ) ty)⟩ ∧
        H.evalOp e₁' addr = H.evalOp e addr ∧
        H.evalOp e₁' (.var vJ) = H.evalOp e vA) →
      ∀ {st : H.State} {o : BOut H.Val H.State H.Outcome},
        ExecBodyO (HLang c I) C' e₁' sJ st o →
        match o with
        | .halt x => ExecBodyO (HLang c I) C e sArm st (.halt x)
        | .cont e₂' st₂ => e₂' = e₁' ∧ ExecBodyO (HLang c I) C e sArm st (.cont e st₂)
  | [], [], _, _, st, o, h => by
    obtain rfl := S11a.execBody_nil h
    exact ⟨rfl, .nil⟩
  | sA :: sArm, sJ :: sJs, hlen, hall, st, o, h => by
    obtain ⟨addr, vA, vJ, ty, rfl, rfl, ha, hv⟩ := hall (sA, sJ) (List.mem_cons_self ..)
    have hrest : ∀ p ∈ sArm.zip sJs, _ := fun p hp => hall p (List.mem_cons_of_mem _ hp)
    rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hst, hb, hr⟩ | ⟨x, hst, rfl⟩ |
        ⟨g, as, vs, rs, st₁, e₁, hcall, _, _, _, _⟩ | ⟨g, as, vs, x, hcall, _, _, _⟩
    · have hst' := hstep_mstore_eq ha hv hst
      have hvs : vs = [] := by
        simp only [H.bindVals, List.length_nil] at hb
        split at hb
        · next hc =>
          have hl : 0 = vs.length := by simpa using (Bool.and_eq_true_iff.mp hc).1
          exact List.eq_nil_of_length_eq_zero hl.symm
        · cases hb
      subst hvs
      have heq : e₁ = e₁' := by
        simp [H.bindVals] at hb
        exact hb.symm
      subst heq
      have hih := execBody_stores_match (C := C) (Nat.succ.inj hlen) hrest hr
      cases o with
      | halt x => exact .step hst' (by simp [HLang, hSyn, H.bindVals]) hih
      | cont e₂' st₂ => exact ⟨hih.1, .step hst' (by simp [HLang, hSyn, H.bindVals]) hih.2⟩
    · exact .halt (hstep_mstore_eq ha hv hst)
    · simp at hcall
    · simp at hcall
  | [], _ :: _, hlen, _, _, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _, _, _ => by cases hlen

private theorem mem_ids_of_block_stmt {f : HFunc} {b : HBlock} (hb : b ∈ f.blocks)
    {s : HStmt} (hs : s ∈ b.body) {o : Operand} (ho : o ∈ s.inst.ops) {x : Nat} (hx : x ∈ o.ids) :
    x ∈ f.ids := by
  simp only [HFunc.ids, List.mem_append, List.mem_flatMap]
  right
  refine ⟨b, hb, ?_⟩
  left; right
  exact ⟨s, hs, Or.inr ⟨o, ho, hx⟩⟩

private theorem mem_ids_of_block_phi {f : HFunc} {b : HBlock} (hb : b ∈ f.blocks)
    {φ : Phi} (hφ : φ ∈ b.phis) {q : Operand × Nat} (hq : q ∈ φ.incoming)
    {x : Nat} (hx : x ∈ q.1.ids) : x ∈ f.ids := by
  simp only [HFunc.ids, List.mem_append, List.mem_flatMap]
  right
  refine ⟨b, hb, ?_⟩
  left; left
  exact ⟨φ, hφ, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, hq, hx⟩)⟩

private theorem mem_ids_of_block_term {f : HFunc} {b : HBlock} (hb : b ∈ f.blocks)
    {o : Operand} (ho : o ∈ b.term.ops) {x : Nat} (hx : x ∈ o.ids) : x ∈ f.ids := by
  simp only [HFunc.ids, List.mem_append, List.mem_flatMap]
  right
  refine ⟨b, hb, ?_⟩
  right
  exact ⟨o, ho, hx⟩

private theorem block?_mem {f : HFunc} {id : Nat} {b : HBlock} (h : f.block? id = some b) :
    b ∈ f.blocks ∧ b.id = id :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private theorem zip_mem_right {α β : Type} :
    ∀ {xs : List α} {ys : List β} {y : β}, xs.length = ys.length → y ∈ ys →
      ∃ x, (x, y) ∈ xs.zip ys
  | [], [], _, _, hm => nomatch hm
  | x :: xs, y' :: ys, y, hl, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, List.mem_cons_self ..⟩
    · obtain ⟨a, ha⟩ := zip_mem_right (Nat.succ.inj hl) hm
      exact ⟨a, List.mem_cons_of_mem _ ha⟩

private theorem find?_of_nodup {id : Nat} {b : HBlock} :
    ∀ {xs : List HBlock}, (xs.map (·.id)).Nodup → b ∈ xs → b.id = id →
      xs.find? (·.id == id) = some b
  | [], _, hm, _ => nomatch hm
  | x :: xs, hnd, hm, hbi => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [hbi]
    · have hne : (x.id == id) = false := by
        rw [beq_eq_false_iff_ne]
        intro h
        apply hnd.1
        rw [h, ← hbi]
        exact List.mem_map.mpr ⟨b, hm, rfl⟩
      rw [hne]
      exact find?_of_nodup hnd.2 hm hbi

private theorem block?_eq_of_zip {f f' : HFunc}
    (hlen : f.blocks.length = f'.blocks.length)
    (hids : ∀ p ∈ f.blocks.zip f'.blocks, p.1.id = p.2.id)
    (hnd : (f.blocks.map (·.id)).Nodup)
    {id : Nat} {b' : HBlock} (hb' : f'.block? id = some b') :
    ∃ b, f.block? id = some b ∧ (b, b') ∈ f.blocks.zip f'.blocks := by
  have hmem' := List.mem_of_find?_eq_some hb'
  have hid' : b'.id = id := by simpa using List.find?_some hb'
  obtain ⟨b, hbp⟩ := zip_mem_right hlen hmem'
  have hbm := (List.of_mem_zip hbp).1
  have hbid : b.id = id := (hids (b, b') hbp).trans hid'
  exact ⟨b, find?_of_nodup hnd hbm hbid, hbp⟩

private theorem arm_not_join {ds : List Diamond} (hnd : (ds.flatMap Diamond.blocks).Nodup)
    {d₁ d₂ : Diamond} (h₁ : d₁ ∈ ds) (h₂ : d₂ ∈ ds) :
    d₁.armA ≠ d₂.join ∧ d₁.armB ≠ d₂.join := by
  induction ds with
  | nil => cases h₁
  | cons d ds ih =>
    simp only [List.flatMap_cons, Diamond.blocks, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · exact ⟨hnd.1.2.1, hnd.2.1.1⟩
    · have hm : d₂.join ∈ ds.flatMap Diamond.blocks :=
        List.mem_flatMap.mpr ⟨d₂, h₂', by simp [Diamond.blocks]⟩
      exact ⟨fun h => hnd.1.2.2 (h ▸ hm), fun h => hnd.2.1.2 (h ▸ hm)⟩
    · have hmA : d₁.armA ∈ ds.flatMap Diamond.blocks :=
        List.mem_flatMap.mpr ⟨d₁, h₁', by simp [Diamond.blocks]⟩
      have hmB : d₁.armB ∈ ds.flatMap Diamond.blocks :=
        List.mem_flatMap.mpr ⟨d₁, h₁', by simp [Diamond.blocks]⟩
      exact ⟨fun h => hnd.2.2.1 (h ▸ hmA), fun h => hnd.2.2.1 (h ▸ hmB)⟩
    · exact ih hnd.2.2.2 h₁' h₂'

private theorem forall₂_eq {α : Type} : ∀ {xs ys : List α}, List.Forall₂ Eq xs ys → xs = ys
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons rfl h => congrArg _ (forall₂_eq h)

private theorem forall₂_refl {α : Type} : ∀ xs : List α, List.Forall₂ Eq xs xs
  | [] => .nil
  | _ :: xs => .cons rfl (forall₂_refl xs)

/-! ## Simulation proof -/

/-- Two-mode simulation relation for `ordered_store_pairs`. -/
private theorem caseEval_mem {F : H.Val → Nat} {env : HEnv} {w tgt : Nat} :
    ∀ {cs : List (Operand × Nat)} {vs : List (Nat × Nat)},
      cs.mapM (H.caseEval F env) = some vs → (w, tgt) ∈ vs → tgt ∈ cs.map (·.2)
  | [], _, h, hm => by simp at h; subst h; cases hm
  | (o, b) :: cs, vs, h, hm => by
    rw [List.mapM_cons] at h
    rcases ho : H.caseEval F env (o, b) with _ | p
    · rw [ho] at h; simp at h
    rcases hr : cs.mapM (H.caseEval F env) with _ | ws
    · rw [ho, hr] at h; simp at h
    rw [ho, hr] at h
    have hvs : p :: ws = vs := by simpa [Option.bind] using h
    subst hvs
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [H.caseEval] at ho
      cases hev : H.evalOp env o with
      | none => simp [hev] at ho
      | some v =>
        simp only [hev, Option.bind_some, Option.map_eq_some_iff] at ho
        obtain ⟨_, _, hp⟩ := ho
        cases hp
        exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (caseEval_mem hr hm)

private theorem stepTerm_goto_succ {I : ExecutionEnv} {env : HEnv} {st st' : H.State} {t : HTerm}
    {d : Nat} (ht : hTRes st (H.stepTerm I env st t) = some (.goto d st')) :
    d ∈ t.succs := by
  cases t with
  | base t =>
    cases t with
    | jump tgt =>
      simp only [H.stepTerm, hTRes, Option.some.injEq, Cfg.TRes.goto.injEq] at ht
      simp [HTerm.succs, Term.succs, ht.1]
    | br c t1 t2 =>
      simp only [H.stepTerm] at ht
      repeat' split at ht
      all_goals simp only [hTRes, Option.some.injEq, Cfg.TRes.goto.injEq] at ht
      all_goals try (rcases ht with ⟨rfl, rfl⟩; simp [HTerm.succs, Term.succs])
      all_goals cases ht
    | brTable scr defT cs =>
      simp only [H.stepTerm] at ht
      repeat' split at ht
      all_goals try (simp [hTRes] at ht; done)
      all_goals simp only [hTRes, Option.some.injEq, Cfg.TRes.goto.injEq] at ht
      all_goals try (cases ht; done)
      all_goals rcases ht with ⟨rfl, rfl⟩
      rename_i x vals _ hc _ _ _ hf
      cases hfd : vals.find? (fun p => p.1 == st.word x) with
        | some p =>
          rw [hfd] at hf
          simp only [Option.map_some, Option.orElse_eq_orElse, Option.orElse] at hf
          cases hf
          have htgt := caseEval_mem hc (List.mem_of_find?_eq_some hfd)
          simp [HTerm.succs, Term.succs, htgt]
        | none =>
          rw [hfd] at hf
          simp only [Option.map_none, Option.orElse_eq_orElse, Option.orElse] at hf
          rw [hf]
          simp [HTerm.succs, Term.succs]
    | ret _ | evmReturn _ _ | evmRevert _ _ | evmInvalid | evmStop | evmSelfDestruct _ | unreachable =>
      simp only [H.stepTerm] at ht
      repeat' (split at ht)
      all_goals simp [hTRes] at ht
  | returnCode _ _ | revertWord _ _ | returnWord _ | revertBareWord _ =>
    simp only [H.stepTerm] at ht
    repeat' (split at ht)
    all_goals simp [hTRes] at ht

private def Q (ds : List Diamond) (f : HFunc) {c : H.Ctx} {I : ExecutionEnv}
    (s' s : (HLang c I).BState) : Prop :=
  let (e', p', i', st') := s'
  let (e, p, i, st) := s
  Ext f e' e ∧ st' = st ∧
  ( (∀ d ∈ ds, i' ≠ d.join) ∧ p' = p ∧ i' = i
    ∨ ∃ d ∈ ds, i' = d.join ∧ (i = d.armA ∨ i = d.armB) ∧ p' = some i )

theorem checkWith_sound {ds : List Diamond} {f f' : HFunc} (hc : checkWith ds f f' = true)
    (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  simp only [checkWith, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hname, hparams⟩, hrets⟩, hlen⟩, hids⟩, hndBlocks⟩, hndRoles⟩, hds⟩, hun⟩ := hc
  have hidsP : ∀ p ∈ f.blocks.zip f'.blocks, p.1.id = p.2.id := fun p hp => by
    simpa using hids p hp
  intro C C' hC ρ args' args st' st o' hargs hst ⟨e', env', he', hbind', hrun'⟩
  have hargsEq : args' = args := forall₂_eq hargs
  subst hargsEq; subst hst
  have hhead : ∃ e, f.blocks.head? = some e ∧ e.id = e'.id := by
    cases hb : f.blocks with
    | nil =>
      cases hb' : f'.blocks with
      | nil => simp [hSyn, hb'] at he'
      | cons _ _ => rw [hb, hb'] at hlen; simp at hlen
    | cons b bs =>
      cases hb' : f'.blocks with
      | nil => rw [hb, hb'] at hlen; simp at hlen
      | cons b' bs' =>
        simp only [hSyn, hb', List.head?_cons, Option.some.injEq] at he'
        subst he'
        have hid0 : b.id = b'.id := hidsP (b, b') (by rw [hb, hb']; exact List.mem_cons_self ..)
        exact ⟨b, by simp, hid0⟩
  obtain ⟨e, he, hidE⟩ := hhead
  have hbind : H.bindVals c.structs {} f.params args' = some env' := by
    simpa [HLang, hSyn, hparams] using hbind'
  -- Reusable body simulation under `Ext f` and `CallLe (Rel.eqSub _) C' C`
  have bodySim : ∀ {l : List HStmt} {ev' ev : HEnv} {st₀ : H.State} {bo' : BOut H.Val H.State H.Outcome},
      StmtsIn f l → Ext f ev' ev → ExecBodyO (HLang c I) C' ev' l st₀ bo' →
      (∃ x, (HLang c I).Excuse x ∧ ExecBodyO (HLang c I) C ev l st₀ (.halt x)) ∨
      ∃ bo, ExecBodyO (HLang c I) C ev l st₀ bo ∧ BoRel f bo' bo := by
    intro l
    induction l with
    | nil =>
      intro ev' ev st₀ bo' _ hev hbo
      obtain rfl := S11a.execBody_nil hbo
      exact .inr ⟨_, .nil, hev, rfl⟩
    | cons s rest ih =>
      intro ev' ev st₀ bo' hin hev hbo
      have hsIn : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∈ f.ids := hin s (List.mem_cons_self ..)
      have hrIn : StmtsIn f rest := fun s' hs' => hin s' (List.mem_cons_of_mem _ hs')
      rcases S11a.execBody_full hbo with ⟨vs, st₁, e₁, hst, hb, hr⟩ | ⟨x, hst, rfl⟩ |
          ⟨g, as, vs, rs, st₁, e₁, hcall, ha, hcc, hb, hr⟩ | ⟨g, as, vs, x, hcall, ha, hcc, rfl⟩
      · obtain ⟨ev₁, hb₁, hev₁⟩ := bindVals_ext hev hb
        rcases ih hrIn hev₁ hr with ⟨x, hx, hrb⟩ | ⟨bo, hrb, hrel⟩
        · exact .inl ⟨x, hx, .step (hstep_ext hev hsIn hst) hb₁ hrb⟩
        · exact .inr ⟨bo, .step (hstep_ext hev hsIn hst) hb₁ hrb, hrel⟩
      · exact .inr ⟨_, .halt (hstep_ext hev hsIn hst), rfl⟩
      · have haIn : ∀ o ∈ as, ∀ x ∈ o.ids, x ∈ f.ids := by
          intro o ho x hx
          exact hsIn o (by simp [hcall, HInst.ops, Inst.args, ho]) x hx
        have ha₁ : as.mapM (H.evalOp ev) = some vs := (mapM_evalOp_ext hev haIn).symm.trans ha
        obtain ⟨fo, hfc, hrf⟩ := hC ρ g vs vs st₀ st₀ _ (forall₂_refl vs) rfl hcc
        have hcall' : hSyn.call? s = some (g, as) := Cfg.hSyn_call.mpr hcall
        rcases hrf with ⟨x, rfl, hx⟩ | hrf
        · exact .inl ⟨x, hx, .callHalt hcall' ha₁ hfc⟩
        · cases fo with
          | halt x => simp [Rel.fres] at hrf
          | ret rs' st₁' =>
            obtain ⟨_, _, hrs, rfl⟩ := hrf
            have hrsEq := forall₂_eq hrs
            subst hrsEq
            obtain ⟨ev₁, hb₁, hev₁⟩ := bindVals_ext hev hb
            rcases ih hrIn hev₁ hr with ⟨x, hx, hrb⟩ | ⟨bo, hrb, hrel⟩
            · exact .inl ⟨x, hx, .call hcall' ha₁ hfc hb₁ hrb⟩
            · exact .inr ⟨bo, .call hcall' ha₁ hfc hb₁ hrb, hrel⟩
      · have haIn : ∀ o ∈ as, ∀ x ∈ o.ids, x ∈ f.ids := by
          intro o ho x hx
          exact hsIn o (by simp [hcall, HInst.ops, Inst.args, ho]) x hx
        have ha₁ : as.mapM (H.evalOp ev) = some vs := (mapM_evalOp_ext hev haIn).symm.trans ha
        have hcall' : hSyn.call? s = some (g, as) := Cfg.hSyn_call.mpr hcall
        obtain ⟨fo, hfc, hrf⟩ := hC ρ g vs vs st₀ st₀ _ (forall₂_refl vs) rfl hcc
        rcases hrf with ⟨x, rfl, hx⟩ | hrf
        · exact .inl ⟨x, hx, .callHalt hcall' ha₁ hfc⟩
        · cases fo with
          | ret _ _ => simp [Rel.fres] at hrf
          | halt x' =>
            obtain rfl := hrf
            exact .inr ⟨_, .callHalt hcall' ha₁ hfc, rfl⟩
  -- Build the Sim relation on C' and C
  have hsim : Sim (HLang c I) C' C f' f (Q ds f) ((Rel.eqSub (HLang c I)).fres ρ) := by
    intro ⟨e', p', i', st'⟩ ⟨e, p, i, st⟩ n' hQ hstep
    obtain ⟨hext, rfl, hmode⟩ := hQ
    rcases hmode with ⟨hNotJoin, rfl, rfl⟩ | ⟨d, hdMem, rfl, hArm, rfl⟩
    · -- Synced mode at block i' (not a join)
      by_cases hIsArm : ∃ d ∈ ds, i' = d.armA ∨ i' = d.armB
      · obtain ⟨d, hdMem, hArm⟩ := hIsArm
        have hdOk := hds d hdMem
        simp only [diamondOk, Bool.and_eq_true] at hdOk
        have h2 := hdOk.2
        cases h1 : f.block? d.armA <;> rw [h1] at h2; · cases h2
        cases h2' : f'.block? d.armA <;> rw [h2'] at h2; · cases h2
        cases h3 : f.block? d.armB <;> rw [h3] at h2; · cases h2
        cases h4 : f'.block? d.armB <;> rw [h4] at h2; · cases h2
        cases h5 : f.block? d.join <;> rw [h5] at h2; · cases h2
        cases h6 : f'.block? d.join <;> rw [h6] at h2; · cases h2
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
        have hArm' : f'.block? i' = some ⟨i', [], [], .base (.jump d.join)⟩ := by
          rcases hArm with rfl | rfl
          · rw [h2', h2.1.1.1.1.1.1.1.1.1.1.2]
          · rw [h4, h2.1.1.1.1.1.1.1.1.1.2]
        cases hstep with
        | goto hb0 he0 hbody0 ht0 =>
          change f'.block? i' = some _ at hb0; rw [hArm'] at hb0; cases hb0
          rw [← Cfg.enter_eq] at he0
          simp only [H.enter, List.mapM_nil, Option.pure_def,
            H.bindVals, List.map_nil, List.length_nil, List.zip_nil_left,
            List.all_nil, List.foldl_nil] at he0
          cases he0
          cases S11a.execBody_nil hbody0
          simp only [HLang, H.stepTerm, hTRes] at ht0
          obtain ⟨rfl, rfl⟩ := ht0
          exact .inr ⟨(e, p', i', st'), ⟨hext, rfl, .inr ⟨d, hdMem, rfl, hArm, rfl⟩⟩, fun _ ho => ho⟩
        | ret hb0 he0 hbody0 ht0 =>
          change f'.block? i' = some _ at hb0; rw [hArm'] at hb0; cases hb0
          cases S11a.execBody_nil hbody0
          simp only [HLang, hSyn, H.stepTerm, hTRes] at ht0
          cases ht0
        | halt hb0 he0 hbody0 ht0 =>
          change f'.block? i' = some _ at hb0; rw [hArm'] at hb0; cases hb0
          cases S11a.execBody_nil hbody0
          simp only [HLang, hSyn, H.stepTerm, hTRes] at ht0
          cases ht0
        | bodyHalt hb0 _ hbody0 =>
          change f'.block? i' = some _ at hb0; rw [hArm'] at hb0; cases hb0
          exact absurd (S11a.execBody_nil hbody0) (by simp)
      · -- Not an arm and not a join => b' = b!
        have hbf' : ∃ b', f'.block? i' = some b' := by
          cases hstep <;> exact ⟨_, by assumption⟩
        obtain ⟨b', hbf'⟩ := hbf'
        obtain ⟨b, hbf, hbp⟩ := block?_eq_of_zip hlen hidsP hndBlocks hbf'
        have hbid : b.id = i' := (block?_mem hbf).2
        have hnotRole : (ds.flatMap Diamond.blocks).contains b.id = false := by
          rw [Bool.eq_false_iff]; intro hmem
          simp only [List.contains_iff_mem, List.mem_flatMap, Diamond.blocks, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          obtain ⟨d, hd, hcase⟩ := hmem
          rw [hbid] at hcase
          rcases hcase with rfl | rfl | rfl
          · exact hIsArm ⟨d, hd, .inl rfl⟩
          · exact hIsArm ⟨d, hd, .inr rfl⟩
          · exact hNotJoin d hd rfl
        have hbb' : b = b' := by
          have := hun (b, b') hbp
          simp only [hnotRole, Bool.false_or, beq_iff_eq] at this
          exact this
        subst hbb'
        have hbf' : f'.block? i' = some b := hbf'
        have hbmem := (block?_mem hbf).1
        have hphiIn : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∈ f.ids :=
          fun φ hφ q hq x hx => mem_ids_of_block_phi hbmem hφ hq hx
        have hstmtsIn : StmtsIn f b.body :=
          fun s hs o ho x hx => mem_ids_of_block_stmt hbmem hs ho hx
        have htermIn : ∀ o ∈ b.term.ops, ∀ x ∈ o.ids, x ∈ f.ids :=
          fun o ho x hx => mem_ids_of_block_term hbmem ho hx
        cases hstep with
        | goto hb0 he0 hbody0 ht0 =>
          change f'.block? i' = some _ at hb0; rw [hbf'] at hb0; cases hb0
          rw [← Cfg.enter_eq] at he0
          obtain ⟨e₁, he₁, hext₁⟩ := enter_added (added_refl b.phis) hphiIn hext he0
          rw [Cfg.enter_eq c I] at he₁
          rcases bodySim hstmtsIn hext₁ hbody0 with ⟨x, hx, hbx⟩ | ⟨bo, hbo, hrel⟩
          · exact .inl ⟨x, hx, .done (.bodyHalt hbf he₁ hbx)⟩
          · cases bo with
            | halt _ => cases hrel
            | cont e₂ st₂ =>
              obtain ⟨hext₂, rfl⟩ := hrel
              have ht₁ := ht0
              change hTRes _ (H.stepTerm I _ _ b.term) = some _ at ht₁
              rw [stepTerm_ext hext₂ htermIn] at ht₁
              refine .inr ⟨_, ⟨hext₂, rfl, .inl ⟨?_, rfl, rfl⟩⟩,
                fun o ho => .next (.goto hbf he₁ hbo ht₁) ho⟩
              intro d hd hEq
              have hdOk := hds d hd
              simp only [diamondOk, Bool.and_eq_true, List.all_eq_true] at hdOk
              have hsucc : d.join ∈ b.term.succs := hEq ▸ stepTerm_goto_succ ht₁
              have hmemPred : b.id ∈ predsOf f d.join := by
                simp only [predsOf, List.mem_filterMap]
                exact ⟨b, hbmem, by simp [hsucc]⟩
              have hArm' := hdOk.1.2 b.id hmemPred
              simp only [Bool.or_eq_true, beq_iff_eq, hbid] at hArm'
              exact hIsArm ⟨d, hd, hArm'⟩
        | ret hb0 he0 hbody0 ht0 =>
          change f'.block? i' = some _ at hb0; rw [hbf'] at hb0; cases hb0
          rw [← Cfg.enter_eq] at he0
          obtain ⟨e₁, he₁, hext₁⟩ := enter_added (added_refl b.phis) hphiIn hext he0
          rw [Cfg.enter_eq c I] at he₁
          rcases bodySim hstmtsIn hext₁ hbody0 with ⟨x, hx, hbx⟩ | ⟨bo, hbo, hrel⟩
          · exact .inl ⟨x, hx, .done (.bodyHalt hbf he₁ hbx)⟩
          · cases bo with
            | halt _ => cases hrel
            | cont e₂ st₂ =>
              obtain ⟨hext₂, rfl⟩ := hrel
              have ht₁ := ht0
              change hTRes _ (H.stepTerm I _ _ b.term) = some _ at ht₁
              rw [stepTerm_ext hext₂ htermIn] at ht₁
              exact .inr ⟨_, .done (.ret hbf he₁ hbo ht₁),
                ⟨(), trivial, forall₂_refl _, rfl⟩⟩
        | halt hb0 he0 hbody0 ht0 =>
          change f'.block? i' = some _ at hb0; rw [hbf'] at hb0; cases hb0
          rw [← Cfg.enter_eq] at he0
          obtain ⟨e₁, he₁, hext₁⟩ := enter_added (added_refl b.phis) hphiIn hext he0
          rw [Cfg.enter_eq c I] at he₁
          rcases bodySim hstmtsIn hext₁ hbody0 with ⟨x, hx, hbx⟩ | ⟨bo, hbo, hrel⟩
          · exact .inl ⟨x, hx, .done (.bodyHalt hbf he₁ hbx)⟩
          · cases bo with
            | halt _ => cases hrel
            | cont e₂ st₂ =>
              obtain ⟨hext₂, rfl⟩ := hrel
              have ht₁ := ht0
              change hTRes _ (H.stepTerm I _ _ b.term) = some _ at ht₁
              rw [stepTerm_ext hext₂ htermIn] at ht₁
              exact .inr ⟨_, .done (.halt hbf he₁ hbo ht₁), rfl⟩
        | bodyHalt hb0 he0 hbody0 =>
          change f'.block? i' = some _ at hb0; rw [hbf'] at hb0; cases hb0
          rw [← Cfg.enter_eq] at he0
          obtain ⟨e₁, he₁, hext₁⟩ := enter_added (added_refl b.phis) hphiIn hext he0
          rw [Cfg.enter_eq c I] at he₁
          rcases bodySim hstmtsIn hext₁ hbody0 with ⟨x, hx, hbx⟩ | ⟨bo, hbo, hrel⟩
          · exact .inl ⟨x, hx, .done (.bodyHalt hbf he₁ hbx)⟩
          · cases bo with
            | cont _ _ => cases hrel
            | halt x =>
              obtain rfl := hrel
              exact .inr ⟨_, .done (.bodyHalt hbf he₁ hbo), rfl⟩
    · -- Deferred mode: f' is at d.join (entered from `some i`), f is at `i` (armA or armB of d)
      have hdOk := hds d hdMem
      simp only [diamondOk, Bool.and_eq_true] at hdOk
      have h2 := hdOk.2
      cases hbA : f.block? d.armA <;> rw [hbA] at h2; · cases h2
      cases hbA' : f'.block? d.armA <;> rw [hbA'] at h2; · cases h2
      cases hbB : f.block? d.armB <;> rw [hbB] at h2; · cases h2
      cases hbB' : f'.block? d.armB <;> rw [hbB'] at h2; · cases h2
      cases hbJ : f.block? d.join <;> rw [hbJ] at h2; · cases h2
      cases hbJ' : f'.block? d.join <;> rw [hbJ'] at h2; · cases h2
      rename_i bA bA' bB bB' bJ bJ'
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h2
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAphis, hBphis⟩, hAterm⟩, hBterm⟩, _⟩, _⟩, hAlen⟩, hBlen⟩,
        hJterm⟩, hJphisTake⟩, hJbodyLen⟩, hJbodyDrop⟩, hJphisNodup⟩, hNewFresh⟩, hTriples⟩ := h2
      have hArmBlock : ∃ bArm, f.block? i = some bArm ∧ bArm.phis = [] ∧
          bArm.term = .base (.jump d.join) ∧ bArm.body.length = d.k ∧
          ∀ idx (hi : idx < d.k),
            storeTripleOk d.armA d.armB bJ'.phis (bA.body[idx]'(by omega)) (bB.body[idx]'(by omega))
              ((bJ'.body.take d.k)[idx]'(by simp [hJbodyLen]; omega)) = true ∧
            ∀ (hl : idx < bArm.body.length), bArm.body[idx]'hl =
              (if i = d.armA then bA.body[idx]'(by omega) else bB.body[idx]'(by omega)) := by
        have hTripleIdx : ∀ idx (hi : idx < d.k),
            storeTripleOk d.armA d.armB bJ'.phis (bA.body[idx]'(by omega)) (bB.body[idx]'(by omega))
              ((bJ'.body.take d.k)[idx]'(by simp [hJbodyLen]; omega)) = true := by
          intro idx hi
          have hmem : ((bA.body[idx]'(by omega), bB.body[idx]'(by omega)),
              ((bJ'.body.take d.k)[idx]'(by simp [hJbodyLen]; omega))) ∈
              (bA.body.zip bB.body).zip (bJ'.body.take d.k) := by
            have hl1 : (bA.body.zip bB.body).length = d.k := by simp [hAlen, hBlen]
            have hl2 : (bJ'.body.take d.k).length = d.k := by simp [hJbodyLen]
            have : idx < ((bA.body.zip bB.body).zip (bJ'.body.take d.k)).length := by simp [hl1, hl2, hi]
            have hget := List.getElem_mem this
            simpa [List.getElem_zip] using hget
          exact hTriples _ hmem
        rcases hArm with rfl | rfl
        · refine ⟨bA, hbA, by simpa using hAphis, hAterm, hAlen, fun idx hi => ⟨hTripleIdx idx hi, fun _ => by simp⟩⟩
        · have hne : d.armB ≠ d.armA := by
            have := hdOk.1.1.1.1.1.1
            exact Ne.symm (by simpa using this)
          refine ⟨bB, hbB, by simpa using hBphis, hBterm, hBlen, fun idx hi => ⟨hTripleIdx idx hi, fun _ => by simp [hne]⟩⟩
      obtain ⟨bArm, hbArm, hArmPhis, hArmTerm, hArmLen, hArmIdx⟩ := hArmBlock
      have hArmMem := (block?_mem hbArm).1
      have hJMem := (block?_mem hbJ).1
      have hPhisEq : bJ'.phis = bJ.phis ++ bJ'.phis.drop bJ.phis.length := by
        conv => lhs; rw [← List.take_append_drop bJ.phis.length bJ'.phis]
        rw [hJphisTake]
      have hAddedPhis : Added (FreshPhi f) bJ.phis bJ'.phis := by
        rw [hPhisEq]
        refine added_append_right _ _ fun φ hφ => ?_
        have hnone := hNewFresh φ hφ
        rw [Option.isNone_iff_eq_none] at hnone
        intro hmem
        have : (f.idSet.find? φ.dst).isSome = true := by
          change inSet (natSet f.ids) φ.dst = true
          rw [Fe.Sonatina.Cfg.natSet_find?_isSome]
          exact List.contains_iff_mem.mpr hmem
        rw [hnone] at this; cases this
      have hJPhiIn : ∀ φ ∈ bJ.phis, ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∈ f.ids :=
        fun φ hφ q hq x hx => mem_ids_of_block_phi hJMem hφ hq hx
      have hJBodyEq : bJ'.body = bJ'.body.take d.k ++ bJ.body := by
        conv => lhs; rw [← List.take_append_drop d.k bJ'.body]
        rw [hJbodyDrop]
      have matchStores : ∀ {e₁' : HEnv} (he0 : H.enter c.structs e' (some i) bJ' = some e₁'),
          ∀ p ∈ bArm.body.zip (bJ'.body.take d.k), ∃ addr vA vJ ty,
            p.1 = ⟨[], .base (.mstore addr vA ty)⟩ ∧
            p.2 = ⟨[], .base (.mstore addr (.var vJ) ty)⟩ ∧
            H.evalOp e₁' addr = H.evalOp e addr ∧
            H.evalOp e₁' (.var vJ) = H.evalOp e vA := by
        intro e₁' he0 p hp
        obtain ⟨idx, hlt', hget⟩ := List.mem_iff_getElem.mp hp
        have hlt : idx < d.k := by
          simp only [List.length_zip, hArmLen, List.length_take, hJbodyLen] at hlt'; omega
        have hpeq : p = (bArm.body[idx]'(by omega), (bJ'.body.take d.k)[idx]'(by simp [hJbodyLen]; omega)) := by
          rw [← hget, List.getElem_zip]
        obtain ⟨hTrip, hArmEqFn⟩ := hArmIdx idx hlt
        have hArmEq := hArmEqFn (by omega)
        subst hpeq
        rw [hArmEq]
        set sA := bA.body[idx]'(by omega)
        set sB := bB.body[idx]'(by omega)
        set sJ := (bJ'.body.take d.k)[idx]'(by simp [hJbodyLen]; omega)
        unfold storeTripleOk at hTrip
        cases hsA : sA with | mk dstA instA =>
        cases dstA with | cons _ _ => simp [hsA] at hTrip | nil =>
        cases instA with | base biA => _ | _ => simp [hsA] at hTrip
        cases biA with | mstore addrA valA tyA => _ | _ => simp [hsA] at hTrip
        cases hsB : sB with | mk dstB instB =>
        cases dstB with | cons _ _ => simp [hsA, hsB] at hTrip | nil =>
        cases instB with | base biB => _ | _ => simp [hsA, hsB] at hTrip
        cases biB with | mstore addrB valB tyB => _ | _ => simp [hsA, hsB] at hTrip
        cases hsJ : sJ with | mk dstJ instJ =>
        cases dstJ with | cons _ _ => simp [hsA, hsB, hsJ] at hTrip | nil =>
        cases instJ with | base biJ => _ | _ => simp [hsA, hsB, hsJ] at hTrip
        cases biJ with | mstore addrJ valJ tyJ => _ | _ => simp [hsA, hsB, hsJ] at hTrip
        cases valJ with | imm _ _ => simp [hsA, hsB, hsJ] at hTrip | var vJ =>
        simp only [hsA, hsB, hsJ, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hTrip
        obtain ⟨⟨⟨⟨⟨hAA, hBA⟩, hTA⟩, hTB⟩, hAddrNoPhi⟩, hPhiFind⟩ := hTrip
        cases hAA; cases hBA; cases hTA; cases hTB
        cases hfind : bJ'.phis.find? (·.dst == vJ) with
        | none => rw [hfind] at hPhiFind; cases hPhiFind
        | some φ =>
          rw [hfind] at hPhiFind
          simp only [Bool.and_eq_true, beq_iff_eq] at hPhiFind
          have hφMem := List.mem_of_find?_eq_some hfind
          have hφDst : φ.dst = vJ := by simpa using List.find?_some hfind
          obtain ⟨o, v, hinc, hev, hget⟩ := enter_lookup_phi hJphisNodup he0 hφMem
          rw [hφDst] at hget
          have hAddrFresh : ∀ x ∈ addrA.ids, ∀ φ' ∈ bJ'.phis, φ'.dst ≠ x := by
            intro x hx φ' hφ' heq
            have h1 := hAddrNoPhi x hx
            simp only [Bool.not_eq_true', List.any_eq_false] at h1
            have := h1 φ' hφ'
            simp [heq] at this
          have hAddrEval1 : H.evalOp e₁' addrA = H.evalOp e' addrA :=
            evalOp_enter_other he0 hAddrFresh
          have hArmMemIdx : (if i = d.armA then sA else sB) ∈ bArm.body := by
            rw [← hArmEq]; exact List.getElem_mem _
          have hAddrInF : ∀ x ∈ addrA.ids, x ∈ f.ids := fun x hx => by
            apply mem_ids_of_block_stmt hArmMem hArmMemIdx (o := addrA) _ hx
            split <;> simp [hsA, hsB, HInst.ops, Inst.args]
          have hAddrEval2 : H.evalOp e' addrA = H.evalOp e addrA :=
            evalOp_ext hext hAddrInF
          split
          · next hiA =>
            subst hiA
            have hValInF : ∀ x ∈ valA.ids, x ∈ f.ids := fun x hx => by
              apply mem_ids_of_block_stmt hArmMem hArmMemIdx (o := valA) _ hx
              simp [hsA, HInst.ops, Inst.args]
            have hEqO : o = valA := Option.some.inj (hinc.symm.trans hPhiFind.1)
            cases hEqO
            refine ⟨addrA, valA, vJ, tyA, rfl, rfl, hAddrEval1.trans hAddrEval2, ?_⟩
            show e₁'[vJ]? = H.evalOp e valA
            rw [hget, ← hev, evalOp_ext hext hValInF]
          · next hiNotA =>
            have hiB : i = d.armB := by rcases hArm with rfl | rfl; exact absurd rfl hiNotA; rfl
            subst hiB
            have hValInF : ∀ x ∈ valB.ids, x ∈ f.ids := fun x hx => by
              apply mem_ids_of_block_stmt hArmMem hArmMemIdx (o := valB) _ hx
              simp [hiNotA, hsB, HInst.ops, Inst.args]
            have hEqO : o = valB := Option.some.inj (hinc.symm.trans hPhiFind.2)
            cases hEqO
            refine ⟨addrA, valB, vJ, tyA, rfl, rfl, hAddrEval1.trans hAddrEval2, ?_⟩
            show e₁'[vJ]? = H.evalOp e valB
            rw [hget, ← hev, evalOp_ext hext hValInF]
      have hEnterArm : (HLang c I).enter e p bArm = some e := by
        simp [Lang.enter, hSyn, hArmPhis, HLang, H.bindVals]
      have hTermArm : ∀ st₁, (HLang c I).term e st₁ bArm.term (.goto d.join st₁) := by
        intro st₁; simp [HLang, hArmTerm, H.stepTerm, hTRes]
      have hJStmtsIn : StmtsIn f bJ.body :=
        fun s hs o ho x hx => mem_ids_of_block_stmt hJMem hs ho hx
      have hJTermIn : ∀ o ∈ bJ.term.ops, ∀ x ∈ o.ids, x ∈ f.ids :=
        fun o ho x hx => mem_ids_of_block_term hJMem ho hx
      cases hstep with
      | goto hb0 he0 hbody0 ht0 =>
        change f'.block? d.join = some _ at hb0; rw [hbJ'] at hb0; cases hb0
        rw [← Cfg.enter_eq] at he0
        obtain ⟨e₁, he₁, hext₁⟩ := enter_added hAddedPhis hJPhiIn hext he0
        rw [Cfg.enter_eq c I] at he₁
        change ExecBodyO (HLang c I) C' _ bJ'.body _ _ at hbody0
        rw [hJBodyEq] at hbody0
        rcases execBody_append_split hbody0 with ⟨x, hno, _⟩ | ⟨eMid, stMid, hSunk, hRest⟩
        · cases hno
        · obtain ⟨rfl, hArmBody⟩ := execBody_stores_match (by simp [hArmLen, hJbodyLen]) (matchStores he0) hSunk
          have hArmBlockStep : OneBlock (HLang c I) C f (e, p, i, st') (.next (e, some i, d.join, stMid)) :=
            .goto hbArm hEnterArm hArmBody (hTermArm stMid)
          rcases bodySim hJStmtsIn hext₁ hRest with ⟨x, hx, hbx⟩ | ⟨bo, hbo, hrel⟩
          · exact .inl ⟨x, hx, .next hArmBlockStep (.done (.bodyHalt hbJ he₁ hbx))⟩
          · cases bo with
            | halt _ => cases hrel
            | cont e₂ st₂ =>
              obtain ⟨hext₂, rfl⟩ := hrel
              have ht₁ := ht0
              change hTRes _ (H.stepTerm I _ _ bJ'.term) = some _ at ht₁
              rw [hJterm, stepTerm_ext hext₂ hJTermIn] at ht₁
              refine .inr ⟨_, ⟨hext₂, rfl, .inl ⟨?_, rfl, rfl⟩⟩,
                fun o ho => .next hArmBlockStep (.next (.goto hbJ he₁ hbo ht₁) ho)⟩
              intro d' hd' hEq
              have hd'Ok := hds d' hd'
              simp only [diamondOk, Bool.and_eq_true, List.all_eq_true] at hd'Ok
              have hsucc : d'.join ∈ bJ.term.succs := hEq ▸ stepTerm_goto_succ ht₁
              have hmemPred : bJ.id ∈ predsOf f d'.join := by
                simp only [predsOf, List.mem_filterMap]
                exact ⟨bJ, hJMem, by simp [hsucc]⟩
              have hArm' := hd'Ok.1.2 bJ.id hmemPred
              have hbid : bJ.id = d.join := (block?_mem hbJ).2
              simp only [Bool.or_eq_true, beq_iff_eq, hbid] at hArm'
              have hnj := arm_not_join hndRoles hd' hdMem
              rcases hArm' with hA | hB
              · exact hnj.1 hA.symm
              · exact hnj.2 hB.symm
      | ret hb0 he0 hbody0 ht0 =>
        change f'.block? d.join = some _ at hb0; rw [hbJ'] at hb0; cases hb0
        rw [← Cfg.enter_eq] at he0
        obtain ⟨e₁, he₁, hext₁⟩ := enter_added hAddedPhis hJPhiIn hext he0
        rw [Cfg.enter_eq c I] at he₁
        change ExecBodyO (HLang c I) C' _ bJ'.body _ _ at hbody0
        rw [hJBodyEq] at hbody0
        rcases execBody_append_split hbody0 with ⟨x, hno, _⟩ | ⟨eMid, stMid, hSunk, hRest⟩
        · cases hno
        · obtain ⟨rfl, hArmBody⟩ := execBody_stores_match (by simp [hArmLen, hJbodyLen]) (matchStores he0) hSunk
          have hArmBlockStep : OneBlock (HLang c I) C f (e, p, i, st') (.next (e, some i, d.join, stMid)) :=
            .goto hbArm hEnterArm hArmBody (hTermArm stMid)
          rcases bodySim hJStmtsIn hext₁ hRest with ⟨x, hx, hbx⟩ | ⟨bo, hbo, hrel⟩
          · exact .inl ⟨x, hx, .next hArmBlockStep (.done (.bodyHalt hbJ he₁ hbx))⟩
          · cases bo with
            | halt _ => cases hrel
            | cont e₂ st₂ =>
              obtain ⟨hext₂, rfl⟩ := hrel
              have ht₁ := ht0
              change hTRes _ (H.stepTerm I _ _ bJ'.term) = some _ at ht₁
              rw [hJterm, stepTerm_ext hext₂ hJTermIn] at ht₁
              exact .inr ⟨_, .next hArmBlockStep (.done (.ret hbJ he₁ hbo ht₁)),
                ⟨(), trivial, forall₂_refl _, rfl⟩⟩
      | halt hb0 he0 hbody0 ht0 =>
        change f'.block? d.join = some _ at hb0; rw [hbJ'] at hb0; cases hb0
        rw [← Cfg.enter_eq] at he0
        obtain ⟨e₁, he₁, hext₁⟩ := enter_added hAddedPhis hJPhiIn hext he0
        rw [Cfg.enter_eq c I] at he₁
        change ExecBodyO (HLang c I) C' _ bJ'.body _ _ at hbody0
        rw [hJBodyEq] at hbody0
        rcases execBody_append_split hbody0 with ⟨x, hno, _⟩ | ⟨eMid, stMid, hSunk, hRest⟩
        · cases hno
        · obtain ⟨rfl, hArmBody⟩ := execBody_stores_match (by simp [hArmLen, hJbodyLen]) (matchStores he0) hSunk
          have hArmBlockStep : OneBlock (HLang c I) C f (e, p, i, st') (.next (e, some i, d.join, stMid)) :=
            .goto hbArm hEnterArm hArmBody (hTermArm stMid)
          rcases bodySim hJStmtsIn hext₁ hRest with ⟨x, hx, hbx⟩ | ⟨bo, hbo, hrel⟩
          · exact .inl ⟨x, hx, .next hArmBlockStep (.done (.bodyHalt hbJ he₁ hbx))⟩
          · cases bo with
            | halt _ => cases hrel
            | cont e₂ st₂ =>
              obtain ⟨hext₂, rfl⟩ := hrel
              have ht₁ := ht0
              change hTRes _ (H.stepTerm I _ _ bJ'.term) = some _ at ht₁
              rw [hJterm, stepTerm_ext hext₂ hJTermIn] at ht₁
              exact .inr ⟨_, .next hArmBlockStep (.done (.halt hbJ he₁ hbo ht₁)), rfl⟩
      | bodyHalt hb0 he0 hbody0 =>
        change f'.block? d.join = some _ at hb0; rw [hbJ'] at hb0; cases hb0
        rw [← Cfg.enter_eq] at he0
        obtain ⟨e₁, he₁, hext₁⟩ := enter_added hAddedPhis hJPhiIn hext he0
        rw [Cfg.enter_eq c I] at he₁
        change ExecBodyO (HLang c I) C' _ bJ'.body _ _ at hbody0
        rw [hJBodyEq] at hbody0
        rcases execBody_append_split hbody0 with ⟨x, hEq, hSunk⟩ | ⟨eMid, stMid, hSunk, hRest⟩
        · cases hEq
          have hArmHalt := execBody_stores_match (C := C) (by simp [hArmLen, hJbodyLen]) (matchStores he0) hSunk
          exact .inr ⟨_, .done (.bodyHalt hbArm hEnterArm hArmHalt), rfl⟩
        · obtain ⟨rfl, hArmBody⟩ := execBody_stores_match (by simp [hArmLen, hJbodyLen]) (matchStores he0) hSunk
          have hArmBlockStep : OneBlock (HLang c I) C f (e, p, i, st') (.next (e, some i, d.join, stMid)) :=
            .goto hbArm hEnterArm hArmBody (hTermArm stMid)
          rcases bodySim hJStmtsIn hext₁ hRest with ⟨x, hx, hbx⟩ | ⟨bo, hbo, hrel⟩
          · exact .inl ⟨x, hx, .next hArmBlockStep (.done (.bodyHalt hbJ he₁ hbx))⟩
          · cases bo with
            | cont _ _ => cases hrel
            | halt x =>
              obtain rfl := hrel
              exact .inr ⟨_, .next hArmBlockStep (.done (.bodyHalt hbJ he₁ hbo)), rfl⟩
  have hEntryNotJoin : ∀ d ∈ ds, e'.id ≠ d.join := by
    intro d hd hEq
    have hdOk := hds d hd
    simp only [diamondOk, Bool.and_eq_true] at hdOk
    have hheadNe := hdOk.1.1.2
    rw [he] at hheadNe
    simp [hidE, hEq] at hheadNe
  have hQ0 : Q ds f (env', none, e'.id, st') (env', none, e.id, st') :=
    ⟨fun _ _ => rfl, rfl, .inl ⟨hEntryNotJoin, rfl, hidE.symm⟩⟩
  obtain ⟨o, ho, hrel⟩ := hsim.run hrun' _ hQ0
  exact ⟨o, ⟨e, env', he, hbind, ho⟩, hrel⟩

theorem checkFunc_sound {f f' : HFunc} (h : checkFunc f f' = true) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  unfold checkFunc at h
  split at h
  · next heq =>
    have : f = f' := by simpa using heq
    subst this
    exact FuncSim.refl (fundH c I) f
  · exact checkWith_sound h c I

def whyFunc (f f' : HFunc) : Option String :=
  if checkFunc f f' then none
  else some "ordered_store_pairs: diamond store sinking check failed"

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' :=
  PairStep.secCheckUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ hc I => checkFunc_sound hc _ I) h

theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' :=
  PairStep.checkUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ _ hc I => checkFunc_sound hc _ I) he

theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic :=
  PairStep.checkUpdateWith_globalsRead hr

def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  let whySec (S' : HSection) (pre : List HFunc) : Option String :=
    pre.findSome? fun f => match S'.module.func? f.name with
      | some f' => (whyFunc f f').map fun r => s!"{f.name}: {r}"
      | none => some s!"{f.name}: not in the object after the step"
  ((whySec h'.init init).map ("init", ·)) <|> ((whySec h'.runtime runtime).map ("runtime", ·))

end Fe.Sonatina.Stage3.Place.OrderedStorePairs
