import Fe.Sonatina.Cfg.Conv
import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.Stage3.Steps.S11a

/-!
# A clone of a function that reads a `const.ref` for one parameter (`s3/constref`)

`constref_specialize` clones a private function `f` for the calls that pass one static `const.ref $g` as parameter number `k`
(of id `p`): the clone is `f` with the entry block starting with `v = const.ref $g` (`v` fresh) and each use of `p` read as `v`;
the header is `f`'s, so the clone still takes the parameter, and does not use it.  `specialize f name p s0 v` is the clone.

`clone_exec` is the clone's equivalence: when parameter `k` is `cref ty g []`, a run of the clone is a run of `f`, whatever
answers the calls (the same table on both sides, so there is no induction on call depth).  The environments agree on the ids of
`f` (`Agree`), `v` holds the argument and so does `p` in `f`'s: a use of `p` read as `v` is the same value.
-/

namespace Fe.Sonatina.Stage3.Place.ConstRef

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The operand with the variable `p` read as the variable `v`. -/
def subOp (p v : Nat) : Operand → Operand
  | .var x => if x = p then .var v else .var x
  | o => o

/-- The block with `p` read as `v`. -/
def mapBlk (p v : Nat) (b : HBlock) : HBlock :=
  { b with phis := b.phis.map (mapPhi (subOp p v)), body := b.body.map (HStmt.mapOps (subOp p v)),
           term := b.term.mapOps (subOp p v) }

/-- The entry block with the statement `s0` first. -/
def entryBlk (s0 : HStmt) (b : HBlock) : HBlock := { b with body := s0 :: b.body }

/-- The clone of `f` named `name` that reads the result of `s0` (the statement `v = const.ref $g`) where `f` reads its
    parameter `p`. -/
def specialize (f : HFunc) (name : String) (p : Nat) (s0 : HStmt) (v : Nat) : HFunc :=
  { f with name := name,
           blocks := match f.blocks.map (mapBlk p v) with
             | b :: bs => entryBlk s0 b :: bs
             | [] => [] }

/-- What the clone needs of `f`: `v` is no id of `f`, the parameters have distinct ids, and no phi or statement defines `p`. -/
structure CloneOk (f : HFunc) (p v : Nat) : Prop where
  fresh : v ∉ f.ids
  nodup : (f.params.map (·.1)).Nodup
  noRedef : ∀ b ∈ f.blocks, (∀ φ ∈ b.phis, φ.dst ≠ p) ∧ ∀ s ∈ b.body, ∀ d ∈ s.dsts, d.1 ≠ p

/-- The environments of the clone and of `f` agree on the ids of `f`; `v` and `p` hold the argument `a`. -/
def Agree (f : HFunc) (p v : Nat) (a : H.Val) (e' e : HEnv) : Prop :=
  (∀ x ∈ f.ids, e'[x]? = e[x]?) ∧ e'[v]? = some a ∧ e[p]? = some a

section lemmas

variable {f : HFunc} {p v : Nat} {a : H.Val}

theorem agree_op {e' e : HEnv} (h : Agree f p v a e' e) {o : Operand}
    (ho : ∀ x ∈ o.ids, x ∈ f.ids) : H.evalOp e' (subOp p v o) = H.evalOp e o := by
  cases o with
  | imm b n => rfl
  | var x =>
    by_cases hx : x = p
    · subst hx
      simp only [subOp, ↓reduceIte, H.evalOp]
      rw [h.2.1, h.2.2]
    · simp only [subOp, hx, ↓reduceIte, H.evalOp]
      exact h.1 x (ho x (by simp [Operand.ids]))

theorem foldl_insert_agree (X : Nat → Prop) :
    ∀ (l : List ((Nat × Ty) × H.Val)) {e' e : HEnv}, (∀ x, X x → e'[x]? = e[x]?) →
      ∀ x, X x → (l.foldl (fun env q => env.insert q.1.1 q.2) e')[x]? =
        (l.foldl (fun env q => env.insert q.1.1 q.2) e)[x]?
  | [], _, _, h, x, hx => h x hx
  | q :: l, e', e, h, x, hx => by
    simp only [List.foldl_cons]
    refine foldl_insert_agree X l (fun y hy => ?_) x hx
    rw [insert_get, insert_get]
    split
    · rfl
    · exact h y hy

theorem foldl_insert_frame (k : Nat) :
    ∀ (l : List ((Nat × Ty) × H.Val)) {e : HEnv}, (∀ q ∈ l, q.1.1 ≠ k) →
      (l.foldl (fun env q => env.insert q.1.1 q.2) e)[k]? = e[k]?
  | [], _, _ => rfl
  | q :: l, e, h => by
    simp only [List.foldl_cons]
    rw [foldl_insert_frame k l (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')), insert_get]
    simp [h q (List.mem_cons_self ..)]

theorem bindVals_frame {structs : List (String × List Ty)} {e e₁ : HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (h : H.bindVals structs e ds vs = some e₁) {k : Nat} (hk : ∀ d ∈ ds, d.1 ≠ k) : e₁[k]? = e[k]? := by
  unfold H.bindVals at h
  split at h
  · cases h
    exact foldl_insert_frame k _ fun q hq => hk q.1 (List.of_mem_zip hq).1
  · cases h

/-- Binding the same values to the same ids keeps the agreement on the ids of `f`, and the clone's `v` as it was. -/
theorem bind_agree {structs : List (String × List Ty)} (hv : v ∉ f.ids) {e' e e₁' : HEnv} {ds : List (Nat × Ty)}
    {vs : List H.Val} (h : ∀ x ∈ f.ids, e'[x]? = e[x]?) (hds : ∀ d ∈ ds, d.1 ∈ f.ids)
    (hb : H.bindVals structs e' ds vs = some e₁') :
    ∃ e₁, H.bindVals structs e ds vs = some e₁ ∧ (∀ x ∈ f.ids, e₁'[x]? = e₁[x]?) ∧ e₁'[v]? = e'[v]? := by
  have hb₀ := hb
  unfold H.bindVals at hb ⊢
  split at hb
  · next hc =>
    simp only [hc, ↓reduceIte]
    cases hb
    refine ⟨_, rfl, foldl_insert_agree (· ∈ f.ids) _ h, ?_⟩
    exact foldl_insert_frame v _ (fun q hq hqv => hv (hqv ▸ hds q.1 (List.of_mem_zip hq).1))
  · cases hb

end lemmas


/-! ## The statement that makes the argument -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

/-- `v = const.ref $g` gives the reference to the whole global, and keeps the state; it never ends a run otherwise. -/
theorem hstep_constRef {e : HEnv} {st : H.State} {ds : List (Nat × Ty)} {ty : Ty} {g : String}
    {r : SRes H.Val H.State H.Outcome} (h : HStep c I e st ⟨ds, .constRef ty g⟩ r) :
    ∃ st₁, r = .ok [.cref ty g []] st₁ ∧ st₁ = st := by
  cases h with
  | ok hi =>
    simp only [H.stepInst] at hi
    split at hi
    · split at hi
      · cases hi
      · split at hi
        · cases hi
          exact ⟨_, rfl, rfl⟩
        · cases hi
    · cases hi
  | exit hi =>
    simp only [H.stepInst] at hi
    split at hi <;> (try split at hi) <;> (try split at hi) <;> cases hi
  | ub hi =>
    simp only [H.stepInst] at hi
    split at hi <;> (try split at hi) <;> (try split at hi) <;> cases hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs


variable {f : HFunc} {p v : Nat} {a : H.Val}

/-- How the statements of a block end, related: the same state and agreeing environments, or the same halt. -/
def BodyRel (f : HFunc) (p v : Nat) (a : H.Val) : BOut H.Val H.State H.Outcome → BOut H.Val H.State H.Outcome → Prop
  | .cont e₂' st₂', .cont e₂ st₂ => st₂' = st₂ ∧ Agree f p v a e₂' e₂
  | .halt x', .halt x => x' = x
  | _, _ => False

/-- The statements of a block of `f` with `p` read as `v` run as the block's, where the environments agree. -/
theorem body_clone {C : CallRel (HLang c I)} (hv : v ∉ f.ids) {b : HBlock} (hb : b ∈ f.blocks)
    (hp : ∀ s ∈ b.body, ∀ d ∈ s.dsts, d.1 ≠ p) :
    ∀ (l : List HStmt), (∀ s ∈ l, s ∈ b.body) → ∀ {e' e : HEnv} {st : H.State} {o' : BOut H.Val H.State H.Outcome},
      Agree f p v a e' e → ExecBodyO (HLang c I) C e' (l.map (HStmt.mapOps (subOp p v))) st o' →
      ∃ o, ExecBodyO (HLang c I) C e l st o ∧ BodyRel f p v a o' o
  | [], _, e', e, st, o', hA, h => by
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨_, .nil, rfl, hA⟩
  | s :: rest, hl, e', e, st, o', hA, h => by
    have hs : s ∈ b.body := hl s (List.mem_cons_self ..)
    have hBI := HFunc.blockIn hb
    have hops : ∀ o ∈ s.inst.ops, H.evalOp e' (subOp p v o) = H.evalOp e o := fun o ho =>
      agree_op hA (hBI.ops s hs o ho)
    have hds : ∀ d ∈ s.dsts, d.1 ∈ f.ids := fun d hd => hBI.dsts s hs d hd
    simp only [List.map_cons] at h
    rcases S11a.execBody_full h with ⟨vs, st₁, e₁', hst, hbv, hrr⟩ | ⟨x, hst, rfl⟩ |
        ⟨g, as', vs, rs, st₁, e₁', hi, ha, hc, hbv, hrr⟩ | ⟨g, as', vs, x, hi, ha, hc, rfl⟩
    · have hs₀ := hstep_mapOps hops hst
      obtain ⟨e₁, hbv₀, hag, hvv⟩ := bind_agree hv hA.1 hds hbv
      have hpe : e₁[p]? = e[p]? := bindVals_frame hbv₀ (fun d hd => hp s hs d hd)
      have hA₁ : Agree f p v a e₁' e₁ := ⟨hag, hvv.trans hA.2.1, hpe.trans hA.2.2⟩
      obtain ⟨o, ho, hr⟩ := body_clone hv hb hp rest (fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')) hA₁ hrr
      exact ⟨o, .step hs₀ hbv₀ ho, hr⟩
    · exact ⟨.halt x, .halt (hstep_mapOps hops hst), rfl⟩
    · obtain ⟨as, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call hi
      have hargs : ∀ o ∈ as, H.evalOp e' (subOp p v o) = H.evalOp e o := fun o ho =>
        hops o (by rw [hsi]; simpa [HInst.ops, Inst.args] using ho)
      have ha₀ : as.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e') (H.evalOp e) (subOp p v) as hargs]
        exact ha
      obtain ⟨e₁, hbv₀, hag, hvv⟩ := bind_agree hv hA.1 hds hbv
      have hpe : e₁[p]? = e[p]? := bindVals_frame hbv₀ (fun d hd => hp s hs d hd)
      have hA₁ : Agree f p v a e₁' e₁ := ⟨hag, hvv.trans hA.2.1, hpe.trans hA.2.2⟩
      obtain ⟨o, ho, hr⟩ := body_clone hv hb hp rest (fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')) hA₁ hrr
      exact ⟨o, .call (hSyn_call.mpr hsi) ha₀ hc hbv₀ ho, hr⟩
    · obtain ⟨as, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call hi
      have hargs : ∀ o ∈ as, H.evalOp e' (subOp p v o) = H.evalOp e o := fun o ho =>
        hops o (by rw [hsi]; simpa [HInst.ops, Inst.args] using ho)
      have ha₀ : as.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e') (H.evalOp e) (subOp p v) as hargs]
        exact ha
      exact ⟨.halt x, .callHalt (hSyn_call.mpr hsi) ha₀ hc, rfl⟩


/-! ## Blocks -/

theorem phiVals_clone {e' e : HEnv} (prev : Option Nat) (g : Operand → Operand) (phis : List Phi)
    (h : prev = none ∨ ∀ φ ∈ phis, ∀ q ∈ φ.incoming, H.evalOp e' (g q.1) = H.evalOp e q.1) :
    phiVals e' prev (phis.map (mapPhi g)) = phiVals e prev phis := by
  rcases h with rfl | h
  · induction phis with
    | nil => rfl
    | cons φ phis ih => simp [phiVals, phiVal, List.mapM_cons]
  · exact phiVals_mapOps prev phis h

/-- A block of the clone is a block of `f`, with `p` read as `v`, and the entry block has `s0` first. -/
theorem block?_specialize {name : String} {s0 : HStmt} {id : Nat} {b' : HBlock}
    (h : hSyn.block? (specialize f name p s0 v) id = some b') :
    ∃ e0 rest b, f.blocks = e0 :: rest ∧ hSyn.block? f id = some b ∧ b ∈ f.blocks ∧
      ((id = e0.id ∧ b = e0 ∧ b' = entryBlk s0 (mapBlk p v e0)) ∨ (id ≠ e0.id ∧ b' = mapBlk p v b)) := by
  cases hf : f.blocks with
  | nil => simp [specialize, hf, Syn.block?, hSyn] at h
  | cons e0 rest =>
    simp only [specialize, hf, List.map_cons, Syn.block?, hSyn, List.find?_cons] at h
    by_cases hid : e0.id = id
    · subst hid
      simp only [entryBlk, mapBlk, beq_self_eq_true, Option.some.injEq] at h
      subst h
      refine ⟨e0, rest, e0, rfl, ?_, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      · simp [Syn.block?, hSyn, hf]
      · simp [hf]
    · have hb : (e0.id == id) = false := by simpa using hid
      rw [show ((entryBlk s0 (mapBlk p v e0)).id == id) = false from hb] at h
      dsimp only at h
      simp only [List.find?_map, Option.map_eq_some_iff] at h
      obtain ⟨b₁, hr, rfl⟩ := h
      have hr' : rest.find? (fun b : HBlock => b.id == id) = some b₁ := hr
      refine ⟨e0, rest, b₁, rfl, ?_, ?_, .inr ⟨fun h => hid h.symm, rfl⟩⟩
      · simp [Syn.block?, hSyn, hf, hb, hr']
      · exact List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hr')


/-- Entering a block of the clone is entering the block of `f`, where the environments agree on the ids of `f` and `v` holds
    the argument unless the block is entered from nowhere. -/
theorem enter_clone (hv : v ∉ f.ids) {b b' : HBlock} (hb : b ∈ f.blocks) (hp : ∀ φ ∈ b.phis, φ.dst ≠ p)
    (hb' : b'.phis = b.phis.map (mapPhi (subOp p v)))
    {e' e e₁' : HEnv} {prev : Option Nat} (hids : ∀ x ∈ f.ids, e'[x]? = e[x]?) (hpe : e[p]? = some a)
    (hva : e'[v]? = some a ∨ prev = none) (h : H.enter c.structs e' prev b' = some e₁') :
    ∃ e₁, H.enter c.structs e prev b = some e₁ ∧ (∀ x ∈ f.ids, e₁'[x]? = e₁[x]?) ∧ e₁'[v]? = e'[v]? ∧ e₁[p]? = some a := by
  have hBI := HFunc.blockIn hb
  rw [enter_phiVals] at h ⊢
  have hph : phiVals e' prev b'.phis = phiVals e prev b.phis := by
    rw [hb']
    refine phiVals_clone prev (subOp p v) b.phis ?_
    rcases hva with hva | hva
    · exact .inr fun φ hφ q hq => agree_op ⟨hids, hva, hpe⟩ (hBI.phiOps φ hφ q hq)
    · exact .inl hva
  rw [hph] at h
  obtain ⟨vals, hpv, hbv⟩ := Option.bind_eq_some_iff.mp h
  have hmap : b'.phis.map (fun phi => (phi.dst, phi.ty)) = b.phis.map (fun phi => (phi.dst, phi.ty)) := by
    rw [hb']
    simp [mapPhi, List.map_map, Function.comp_def]
  rw [hmap] at hbv
  have hds : ∀ d ∈ (b.phis.map fun phi => (phi.dst, phi.ty)), d.1 ∈ f.ids := by
    intro d hd
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact hBI.phiDst φ hφ
  obtain ⟨e₁, hbv₀, hag, hvv⟩ := bind_agree hv hids hds hbv
  refine ⟨e₁, ?_, hag, hvv, ?_⟩
  · rw [hpv]; exact hbv₀
  · rw [bindVals_frame hbv₀ (k := p) (fun d hd => ?_)]
    · exact hpe
    · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
      exact hp φ hφ

/-- The terminator of a block of the clone ends as the block's, where the environments agree. -/
theorem term_clone (hv : v ∉ f.ids) {b b' : HBlock} (hb : b ∈ f.blocks) (hterm : b'.term = b.term.mapOps (subOp p v))
    {e' e : HEnv} (h : Agree f p v a e' e) {st : H.State} {r : TRes H.Val H.State H.Outcome}
    (ht : (HLang c I).term e' st b'.term r) : (HLang c I).term e st b.term r := by
  have hBI := HFunc.blockIn hb
  rw [hterm] at ht
  change hTRes st (H.stepTerm I e' st (b.term.mapOps (subOp p v))) = some r at ht
  change hTRes st (H.stepTerm I e st b.term) = some r
  rw [stepTerm_mapOps I st (subOp p v) (e₁ := e') (e₂ := e) b.term (fun o ho => agree_op h (hBI.term o ho))] at ht
  exact ht

/-- The states of the clone and of `f` at the start of a block: the same block entered from the same block, the same state,
    environments that agree on the ids of `f`, `p` holds the argument in `f`'s, and `v` in the clone's, unless it is the first
    block, entered from nowhere. -/
def StInv (f : HFunc) (p v : Nat) (a : H.Val) (e0id : Nat) (s' s : HEnv × Option Nat × Nat × H.State) : Prop :=
  ∃ e' e prev id st, s' = (e', prev, id, st) ∧ s = (e, prev, id, st) ∧ (∀ x ∈ f.ids, e'[x]? = e[x]?) ∧ e[p]? = some a ∧
    (e'[v]? = some a ∨ (prev = none ∧ id = e0id))

/-- The first block of the clone: `v = const.ref $g` first, then the statements of `f`'s with `p` read as `v`. -/
theorem body_entry {C : CallRel (HLang c I)} (hv : v ∉ f.ids) {b : HBlock} (hb : b ∈ f.blocks)
    (hp : ∀ s ∈ b.body, ∀ d ∈ s.dsts, d.1 ≠ p) {dty ty : Ty} {g : String} (ha : a = .cref ty g [])
    {e₁' e₁ : HEnv} (hids : ∀ x ∈ f.ids, e₁'[x]? = e₁[x]?) (hpe : e₁[p]? = some a) {st : H.State}
    {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C e₁' (⟨[(v, dty)], .constRef ty g⟩ :: b.body.map (HStmt.mapOps (subOp p v))) st o') :
    ∃ o, ExecBodyO (HLang c I) C e₁ b.body st o ∧ BodyRel f p v a o' o := by
  rcases S11a.execBody_full h with ⟨vs, st₁, e₂', hst, hbv, hrr⟩ | ⟨x, hst, rfl⟩ |
      ⟨g', as', vs, rs, st₁, e₂', hi, -⟩ | ⟨g', as', vs, x, hi, -⟩
  · obtain ⟨st₂, hr, hst₂⟩ := hstep_constRef hst
    injection hr with hvs hst₁
    subst hvs hst₁ hst₂
    have hbv' : H.bindVals c.structs e₁' [(v, dty)] [.cref ty g []] = some e₂' := hbv
    have hv₂ : e₂'[v]? = some a := by
      unfold H.bindVals at hbv'
      split at hbv'
      · cases hbv'
        simp [insert_get, ha]
      · cases hbv'
    have hfr : ∀ x, x ≠ v → e₂'[x]? = e₁'[x]? := fun x hx =>
      bindVals_frame hbv' (fun d hd => by simp only [List.mem_singleton] at hd; subst hd; exact fun h => hx h.symm)
    have hA : Agree f p v a e₂' e₁ :=
      ⟨fun x hx => (hfr x (fun h => hv (h ▸ hx))).trans (hids x hx), hv₂, hpe⟩
    exact body_clone hv hb hp b.body (fun s hs => hs) hA hrr
  · obtain ⟨_, hr, _⟩ := hstep_constRef hst
    cases hr
  · cases hi
  · cases hi


/-- What a block of the clone, entered, is in `f`: the block, its entry, and the shape of the clone's block. -/
theorem block_prep (hok : CloneOk f p v) {name : String} {s0 : HStmt} {e0 : HBlock} (he0 : f.blocks.head? = some e0)
    {s' s : HEnv × Option Nat × Nat × H.State} (hS : StInv f p v a e0.id s' s) {b' : HBlock} {e₁' : HEnv}
    (hb : hSyn.block? (specialize f name p s0 v) s'.2.2.1 = some b')
    (he : (HLang c I).enter s'.1 s'.2.1 b' = some e₁') :
    ∃ b e₁, hSyn.block? f s.2.2.1 = some b ∧ b ∈ f.blocks ∧ (HLang c I).enter s.1 s.2.1 b = some e₁ ∧
      (∀ x ∈ f.ids, e₁'[x]? = e₁[x]?) ∧ e₁[p]? = some a ∧ b'.term = b.term.mapOps (subOp p v) ∧
      ((s.2.2.1 ≠ e0.id ∧ b'.body = b.body.map (HStmt.mapOps (subOp p v)) ∧ e₁'[v]? = some a) ∨
        (s.2.2.1 = e0.id ∧ b'.body = s0 :: b.body.map (HStmt.mapOps (subOp p v)))) := by
  obtain ⟨e', e, prev, id, st, rfl, rfl, hids, hpe, hva⟩ := hS
  obtain ⟨e0', rest, b, hf, hbf, hbm, hcase⟩ := block?_specialize hb
  have he0' : e0' = e0 := by
    rw [hf] at he0
    exact Option.some.inj he0
  subst he0'
  have hphis : b'.phis = b.phis.map (mapPhi (subOp p v)) := by
    rcases hcase with ⟨-, rfl, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  have hpb := (hok.noRedef b hbm).1
  have hva' : e'[v]? = some a ∨ prev = none := by
    rcases hva with h | h
    · exact .inl h
    · exact .inr h.1
  have he₂ : H.enter c.structs e' prev b' = some e₁' := by
    rw [enter_eq c I]; exact he
  obtain ⟨e₁, hen, hag, hvv, hpe₁⟩ := enter_clone hok.fresh hbm hpb hphis hids hpe hva' he₂
  have hen₂ : (HLang c I).enter e prev b = some e₁ := by
    rw [← enter_eq c I]; exact hen
  refine ⟨b, e₁, hbf, hbm, hen₂, hag, hpe₁, ?_, ?_⟩
  · rcases hcase with ⟨-, rfl, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  · rcases hcase with ⟨hid, rfl, rfl⟩ | ⟨hid, rfl⟩
    · exact .inr ⟨hid, rfl⟩
    · refine .inl ⟨hid, rfl, ?_⟩
      rcases hva with h | h
      · rw [hvv]; exact h
      · exact absurd h.2 hid


/-- The statements of a block of the clone, from the first block's or another's shape. -/
theorem body_of_prep {C : CallRel (HLang c I)} (hok : CloneOk f p v) {dty ty : Ty} {g : String} (ha : a = .cref ty g [])
    {e0 b b' : HBlock} {id : Nat} (hb : b ∈ f.blocks) {e₁' e₁ : HEnv} (hids : ∀ x ∈ f.ids, e₁'[x]? = e₁[x]?)
    (hpe : e₁[p]? = some a) {st : H.State} {o' : BOut H.Val H.State H.Outcome}
    (hcase : (id ≠ e0.id ∧ b'.body = b.body.map (HStmt.mapOps (subOp p v)) ∧ e₁'[v]? = some a) ∨
      (id = e0.id ∧ b'.body = ⟨[(v, dty)], .constRef ty g⟩ :: b.body.map (HStmt.mapOps (subOp p v))))
    (h : ExecBodyO (HLang c I) C e₁' b'.body st o') :
    ∃ o, ExecBodyO (HLang c I) C e₁ b.body st o ∧ BodyRel f p v a o' o := by
  have hp := (hok.noRedef b hb).2
  rcases hcase with ⟨-, hbody, hva⟩ | ⟨-, hbody⟩
  · rw [hbody] at h
    exact body_clone hok.fresh hb hp b.body (fun s hs => hs) ⟨hids, hva, hpe⟩ h
  · rw [hbody] at h
    exact body_entry hok.fresh hb hp ha hids hpe h

/-- A block of the clone that goes on is a block of `f` that goes on. -/
theorem oneBlock_clone_next {C : CallRel (HLang c I)} (hok : CloneOk f p v) {name : String} {dty ty : Ty} {g : String}
    (ha : a = .cref ty g []) {e0 : HBlock} (he0 : f.blocks.head? = some e0) {s' s t' : (HLang c I).BState}
    (h : OneBlock (HLang c I) C (specialize f name p ⟨[(v, dty)], .constRef ty g⟩ v) s' (.next t'))
    (hS : StInv f p v a e0.id s' s) :
    ∃ t, OneBlock (HLang c I) C f s (.next t) ∧ StInv f p v a e0.id t' t := by
  obtain ⟨env, prev, id, st⟩ := s'
  revert hS
  cases h with
  | goto hb he hbody ht =>
    intro hS
    have hS₀ := hS
    obtain ⟨e', e, prev', id', st', hs', rfl, -⟩ := hS₀
    simp only [Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hs'
    obtain ⟨b, e₁, hbf, hbm, hen, hag, hpe₁, hterm, hcase⟩ := block_prep hok he0 hS hb he
    obtain ⟨o, hbody₀, hrel⟩ := body_of_prep hok ha hbm hag hpe₁ hcase hbody
    cases o with
    | halt x => exact hrel.elim
    | cont env₂₀ st₂₀ =>
      obtain ⟨rfl, hA⟩ := hrel
      exact ⟨_, .goto hbf hen hbody₀ (term_clone hok.fresh hbm hterm hA ht), _, _, _, _, _, rfl, rfl, hA.1, hA.2.2, .inl hA.2.1⟩

/-- A block of the clone that ends the function is a block of `f` that ends it so. -/
theorem oneBlock_clone_done {C : CallRel (HLang c I)} (hok : CloneOk f p v) {name : String} {dty ty : Ty} {g : String}
    (ha : a = .cref ty g []) {e0 : HBlock} (he0 : f.blocks.head? = some e0) {s' s : (HLang c I).BState}
    {o : (HLang c I).FO}
    (h : OneBlock (HLang c I) C (specialize f name p ⟨[(v, dty)], .constRef ty g⟩ v) s' (.done o))
    (hS : StInv f p v a e0.id s' s) : OneBlock (HLang c I) C f s (.done o) := by
  obtain ⟨env, prev, id, st⟩ := s'
  revert hS
  cases h with
  | ret hb he hbody ht =>
    intro hS
    have hS₀ := hS
    obtain ⟨e', e, prev', id', st', hs', rfl, -⟩ := hS₀
    simp only [Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hs'
    obtain ⟨b, e₁, hbf, hbm, hen, hag, hpe₁, hterm, hcase⟩ := block_prep hok he0 hS hb he
    obtain ⟨o, hbody₀, hrel⟩ := body_of_prep hok ha hbm hag hpe₁ hcase hbody
    cases o with
    | halt x => exact hrel.elim
    | cont env₂₀ st₂₀ =>
      obtain ⟨rfl, hA⟩ := hrel
      exact .ret hbf hen hbody₀ (term_clone hok.fresh hbm hterm hA ht)
  | halt hb he hbody ht =>
    intro hS
    have hS₀ := hS
    obtain ⟨e', e, prev', id', st', hs', rfl, -⟩ := hS₀
    simp only [Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hs'
    obtain ⟨b, e₁, hbf, hbm, hen, hag, hpe₁, hterm, hcase⟩ := block_prep hok he0 hS hb he
    obtain ⟨o, hbody₀, hrel⟩ := body_of_prep hok ha hbm hag hpe₁ hcase hbody
    cases o with
    | halt x => exact hrel.elim
    | cont env₂₀ st₂₀ =>
      obtain ⟨rfl, hA⟩ := hrel
      exact .halt hbf hen hbody₀ (term_clone hok.fresh hbm hterm hA ht)
  | bodyHalt hb he hbody =>
    intro hS
    have hS₀ := hS
    obtain ⟨e', e, prev', id', st', hs', rfl, -⟩ := hS₀
    simp only [Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hs'
    obtain ⟨b, e₁, hbf, hbm, hen, hag, hpe₁, hterm, hcase⟩ := block_prep hok he0 hS hb he
    obtain ⟨o, hbody₀, hrel⟩ := body_of_prep hok ha hbm hag hpe₁ hcase hbody
    cases o with
    | cont env₂₀ st₂₀ => exact hrel.elim
    | halt x =>
      obtain rfl := hrel
      exact .bodyHalt hbf hen hbody₀

/-- A run of the clone from a block is a run of `f` from the block of the same state. -/
theorem execBlocks_clone {C : CallRel (HLang c I)} (hok : CloneOk f p v) {name : String} {dty ty : Ty} {g : String}
    (ha : a = .cref ty g []) {e0 : HBlock} (he0 : f.blocks.head? = some e0) {s' : (HLang c I).BState}
    {o : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C (specialize f name p ⟨[(v, dty)], .constRef ty g⟩ v) s' o) :
    ∀ s, StInv f p v a e0.id s' s → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro s hS
    obtain ⟨t, ho, hT⟩ := oneBlock_clone_next hok ha he0 h₁ hS
    exact .next ho (ih t hT)
  | done h₁ =>
    intro s hS
    exact .done (oneBlock_clone_done hok ha he0 h₁ hS)


theorem foldl_zip_get (env : HEnv) : ∀ (l : List (Nat × Ty)) (vs : List H.Val) (k : Nat) (d : Nat × Ty) (w : H.Val),
    (l.map (·.1)).Nodup → l[k]? = some d → vs[k]? = some w →
    ((l.zip vs).foldl (fun env q => env.insert q.1.1 q.2) env)[d.1]? = some w
  | [], _, k, d, w, _, h, _ => by simp at h
  | d0 :: l, vs, k, d, w, hnd, hl, hv => by
    cases vs with
    | nil => simp at hv
    | cons w0 vs =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hl hv
        subst hl hv
        have hnd' := (List.nodup_cons.mp hnd).1
        rw [foldl_insert_frame d0.1 (l.zip vs) (fun q hq hqk => by
          have hm := List.mem_map_of_mem (f := fun x : Nat × Ty => x.1) (List.of_mem_zip hq).1
          rw [hqk] at hm
          exact hnd' hm), insert_get]
        simp
      | succ k =>
        simp only [List.getElem?_cons_succ] at hl hv
        exact foldl_zip_get _ l vs k d w (List.nodup_cons.mp hnd).2 hl hv

/-- The parameter `k` of a call holds the argument number `k`, if the parameters have distinct ids. -/
theorem bind_param {structs : List (String × List Ty)} {env : HEnv} {params : List (Nat × Ty)} {args : List H.Val}
    (hnd : (params.map (·.1)).Nodup) (h : H.bindVals structs {} params args = some env) {k : Nat} {d : Nat × Ty}
    {w : H.Val} (hk : params[k]? = some d) (hw : args[k]? = some w) : env[d.1]? = some w := by
  unfold H.bindVals at h
  split at h
  · cases h
    exact foldl_zip_get {} params args k d w hnd hk hw
  · cases h

/-- **The clone is the function.**  When parameter `k` holds `cref ty g []`, a run of the clone is a run of `f`, for any answers
    to the calls. -/
theorem clone_exec {C : CallRel (HLang c I)} (hok : CloneOk f p v) {name : String} {dty ty : Ty} {g : String} {k : Nat}
    {pty : Ty} (hk : f.params[k]? = some (p, pty)) {e0 : HBlock} (he0 : f.blocks.head? = some e0)
    {args : List H.Val} (hargs : args[k]? = some (.cref ty g [])) {st : H.State} {o : (HLang c I).FO}
    (h : ExecFuncO (HLang c I) C (specialize f name p ⟨[(v, dty)], .constRef ty g⟩ v) args st o) :
    ExecFuncO (HLang c I) C f args st o := by
  obtain ⟨e', env, he', hp, hr⟩ := h
  have hpe : env[p]? = some (.cref ty g []) := bind_param hok.nodup hp hk hargs
  cases hf : f.blocks with
  | nil => simp [hf] at he0
  | cons e rest =>
    have hee : e = e0 := by simpa [hf] using he0
    subst hee
    have he'' : entryBlk ⟨[(v, dty)], .constRef ty g⟩ (mapBlk p v e) = e' := by
      change (specialize f name p ⟨[(v, dty)], .constRef ty g⟩ v).blocks.head? = some e' at he'
      simpa [specialize, hf] using he'
    subst he''
    refine ⟨e, env, he0, hp, ?_⟩
    exact execBlocks_clone (a := .cref ty g []) hok rfl he0 hr (env, none, e.id, st)
      ⟨env, env, none, e.id, st, rfl, rfl, fun _ _ => rfl, hpe, .inr ⟨rfl, rfl⟩⟩

end sim

end Fe.Sonatina.Stage3.Place.ConstRef
