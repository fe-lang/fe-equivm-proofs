import Fe.Sonatina.Stage3.Steps.ConstRefClone
import Fe.Sonatina.Stage3.Steps.Clone
import Fe.Sonatina.Stage3.Steps.AggAlias

/-!
# The calls of a clone (`s3/constref`)

A caller that passes a static `const.ref $g` as the argument `k` of a call of `f` calls the clone of `f` for `g` instead
(`rwFunc`).  A variable is **static** when a `const.ref $g` statement is the only thing that defines it (not a parameter, a
phi, or another statement's result): at every point it holds nothing or `cref ty g []` (`SInv`: binding only ever writes a
destination), so a call that evaluated it passes the reference.  The calls of the clone are the calls of `f` at the
arguments the clone is made for (`CLhyp`: the table `C` answers a call of the clone as it answers `f`'s), and a caller with
its static calls rewritten runs as it was (`rwSim`).
-/

namespace Fe.Sonatina.Stage3.Place.ConstRef

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- A clone as the checker knows it: the clone, and the type and global of the `const.ref` its parameter is fixed to. -/
structure Site where
  fn : Clone.Fn
  ty : Ty
  g : String
  deriving Repr, DecidableEq

/-- The statement `x = const.ref $g` at the type `ty`. -/
def isDef (s : HStmt) (x : Nat) (ty : Ty) (g : String) : Bool :=
  match s.dsts, s.inst with
  | [(y, _)], .constRef ty' g' => y == x && decide (ty' = ty) && g' == g
  | _, _ => false

/-- Nothing but `const.ref $g` at `ty` defines `x` in `f`: not a parameter, not a phi, and each statement that defines it is
    that statement. -/
def OnlyDef (f : HFunc) (x : Nat) (ty : Ty) (g : String) : Prop :=
  (∀ d ∈ f.params, d.1 ≠ x) ∧ ∀ b ∈ f.blocks, (∀ φ ∈ b.phis, φ.dst ≠ x) ∧
    ∀ s ∈ b.body, (∀ d ∈ s.dsts, d.1 ≠ x) ∨ isDef s x ty g = true

instance (f : HFunc) (x : Nat) (ty : Ty) (g : String) : Decidable (OnlyDef f x ty g) := by
  unfold OnlyDef; infer_instance

/-- The static variables of `f`, with the type and global of their `const.ref`. -/
def statics (f : HFunc) : List (Nat × Ty × String) :=
  f.blocks.flatMap fun b => b.body.filterMap fun s =>
    match s.dsts, s.inst with
    | [(x, _)], .constRef ty g => if decide (OnlyDef f x ty g) then some (x, ty, g) else none
    | _, _ => none

theorem onlyDef_of_mem {f : HFunc} {q : Nat × Ty × String} (h : q ∈ statics f) : OnlyDef f q.1 q.2.1 q.2.2 := by
  obtain ⟨b, -, hq⟩ := List.mem_flatMap.mp h
  obtain ⟨s, -, hs⟩ := List.mem_filterMap.mp hq
  rcases hd : s.dsts with _ | ⟨⟨x, w⟩, _ | ⟨_, _⟩⟩ <;> simp only [hd] at hs
  · cases hs
  · rcases hi : s.inst <;> simp only [hi] at hs <;> try cases hs
    split at hs
    · next hc => cases hs; exact of_decide_eq_true hc
    · cases hs
  · cases hs

/-- The variables of `S` hold nothing or their reference. -/
def SInv (S : List (Nat × Ty × String)) (e : HEnv) : Prop :=
  ∀ q ∈ S, e[q.1]? = none ∨ e[q.1]? = some (.cref q.2.1 q.2.2 [])

/-- The call `g as` rewritten to the call of the clone made for a static argument. -/
def pick (cs : List Site) (S : List (Nat × Ty × String)) (g : String) (as : List Operand) : Option Site :=
  cs.find? fun c => c.fn.orig == g && match as[c.fn.arg]? with
    | some (.var x) => decide ((x, c.ty, c.g) ∈ S)
    | _ => false

/-- The statement with its call rewritten. -/
def rwStmt (cs : List Site) (S : List (Nat × Ty × String)) (s : HStmt) : HStmt :=
  match s.inst with
  | .base (.call g as) =>
    match pick cs S g as with
    | some c => ⟨s.dsts, .base (.call c.fn.name as)⟩
    | none => s
  | _ => s

/-- The function with the calls of its statements rewritten. -/
def rwFunc (cs : List Site) (f : HFunc) : HFunc :=
  { f with blocks := f.blocks.map fun b => { b with body := b.body.map (rwStmt cs (statics f)) } }

/-- The table answers a call of a clone at its argument as it answers the call of the original. -/
def CLhyp {c : H.Ctx} {I : ExecutionEnv} (C : CallRel (HLang c I)) (cs : List Site) : Prop :=
  ∀ q ∈ cs, ∀ vs st o, vs[q.fn.arg]? = some (.cref q.ty q.g []) → C q.fn.name vs st o → C q.fn.orig vs st o

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

theorem hstep_constRef' {e : HEnv} {st : H.State} {s : HStmt} {ty : Ty} {g : String}
    {r : SRes H.Val H.State H.Outcome} (h : HStep c I e st s r) (hi : s.inst = .constRef ty g) :
    ∃ st₁, r = .ok [.cref ty g []] st₁ ∧ st₁ = st := by
  obtain ⟨ds, inst⟩ := s
  simp only at hi
  subst hi
  exact hstep_constRef h

theorem hstep_not_call {e : HEnv} {st : H.State} {ds : List (Nat × Ty)} {g : String} {as : List Operand}
    {r : SRes H.Val H.State H.Outcome} (h : HStep c I e st ⟨ds, .base (.call g as)⟩ r) : False := by
  cases h with
  | ok hi => simp [H.stepInst] at hi
  | exit hi => simp [H.stepInst] at hi
  | ub hi => simp [H.stepInst] at hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs


theorem isDef_spec {s : HStmt} {x : Nat} {ty : Ty} {g : String} (h : isDef s x ty g = true) :
    ∃ w, s.dsts = [(x, w)] ∧ s.inst = .constRef ty g := by
  unfold isDef at h
  rcases hd : s.dsts with _ | ⟨⟨y, w⟩, _ | ⟨_, _⟩⟩ <;> simp only [hd] at h
  · cases h
  · rcases hi : s.inst <;> simp only [hi] at h <;> try cases h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨w, rfl, rfl⟩
  · cases h

theorem bindVals_single_get {structs : List (String × List Ty)} {e e₁ : HEnv} {x : Nat} {w : Ty} {val : H.Val}
    (h : H.bindVals structs e [(x, w)] [val] = some e₁) : e₁[x]? = some val := by
  unfold H.bindVals at h
  split at h
  · cases h
    simp [insert_get]
  · cases h

/-- Binding the destinations of a statement of `f` keeps the variables of `S` holding nothing or their reference. -/
theorem sinv_bind {S : List (Nat × Ty × String)} {f : HFunc} (hS : ∀ q ∈ S, OnlyDef f q.1 q.2.1 q.2.2) {b : HBlock}
    (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {structs : List (String × List Ty)} {e e₁ : HEnv}
    {vs : List H.Val} (hinv : SInv S e) (hbv : H.bindVals structs e s.dsts vs = some e₁)
    (hvs : ∀ ty g, s.inst = .constRef ty g → vs = [.cref ty g []]) : SInv S e₁ := by
  intro q hq
  by_cases hx : ∀ d ∈ s.dsts, d.1 ≠ q.1
  · rw [bindVals_frame hbv hx]
    exact hinv q hq
  · rcases ((hS q hq).2 b hb).2 s hs with h | hdef
    · exact absurd h hx
    · obtain ⟨w, hd, hi⟩ := isDef_spec hdef
      rw [hvs _ _ hi, hd] at hbv
      exact .inr (bindVals_single_get hbv)

/-- Entering a block of `f` keeps it. -/
theorem sinv_enter {S : List (Nat × Ty × String)} {f : HFunc} (hS : ∀ q ∈ S, OnlyDef f q.1 q.2.1 q.2.2) {b : HBlock}
    (hb : b ∈ f.blocks) {structs : List (String × List Ty)} {e e₁ : HEnv} {prev : Option Nat} (hinv : SInv S e)
    (h : H.enter structs e prev b = some e₁) : SInv S e₁ := by
  intro q hq
  rw [enter_phiVals] at h
  obtain ⟨vals, -, hbv⟩ := Option.bind_eq_some_iff.mp h
  rw [bindVals_frame hbv (k := q.1) (fun d hd => ?_)]
  · exact hinv q hq
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact ((hS q hq).2 b hb).1 φ hφ

/-- The parameters bound at a call hold nothing of the static variables. -/
theorem sinv_params {S : List (Nat × Ty × String)} {f : HFunc} (hS : ∀ q ∈ S, OnlyDef f q.1 q.2.1 q.2.2)
    {structs : List (String × List Ty)} {env : HEnv} {args : List H.Val}
    (h : H.bindVals structs {} f.params args = some env) : SInv S env := by
  intro q hq
  rw [bindVals_frame h (k := q.1) (hS q hq).1]
  exact .inl rfl

theorem rwStmt_cases (cs : List Site) (S : List (Nat × Ty × String)) (s : HStmt) :
    rwStmt cs S s = s ∨ ∃ g as q, s.inst = .base (.call g as) ∧ pick cs S g as = some q ∧
      rwStmt cs S s = ⟨s.dsts, .base (.call q.fn.name as)⟩ := by
  unfold rwStmt
  split
  · next g as hi =>
    split
    · next q hq => exact .inr ⟨g, as, q, hi, hq, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- A call of the pick: the original's name and a static argument. -/
theorem pick_spec {cs : List Site} {S : List (Nat × Ty × String)} {g : String} {as : List Operand} {q : Site}
    (h : pick cs S g as = some q) : q ∈ cs ∧ q.fn.orig = g ∧ ∃ x, as[q.fn.arg]? = some (.var x) ∧ (x, q.ty, q.g) ∈ S := by
  unfold pick at h
  have hm := List.mem_of_find?_eq_some h
  have hq := List.find?_some h
  refine ⟨hm, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  refine ⟨hq.1, ?_⟩
  rcases ha : as[q.fn.arg]? with _ | o
  · simp [ha] at hq
  · cases o with
    | imm b n => simp [ha] at hq
    | var x =>
      simp only [ha, decide_eq_true_eq] at hq
      exact ⟨x, rfl, hq.2⟩

/-- The statements of a block with their calls rewritten run as the block's. -/
theorem body_rw {C : CallRel (HLang c I)} {f : HFunc} {cs : List Site} {S : List (Nat × Ty × String)}
    (hCL : CLhyp C cs) (hS : ∀ q ∈ S, OnlyDef f q.1 q.2.1 q.2.2) {b : HBlock} (hb : b ∈ f.blocks) :
    ∀ (l : List HStmt), (∀ s ∈ l, s ∈ b.body) → ∀ {e : HEnv} {st : H.State} {o : BOut H.Val H.State H.Outcome},
      SInv S e → ExecBodyO (HLang c I) C e (l.map (rwStmt cs S)) st o →
      ExecBodyO (HLang c I) C e l st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ → SInv S e₂
  | [], _, e, st, o, hinv, h => by
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.nil, fun e₂ st₂ h => by cases h; exact hinv⟩
  | s :: rest, hl, e, st, o, hinv, h => by
    have hs : s ∈ b.body := hl s (List.mem_cons_self ..)
    have hl' : ∀ s' ∈ rest, s' ∈ b.body := fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')
    simp only [List.map_cons] at h
    rcases rwStmt_cases cs S s with hr | ⟨g, as, q, hsi, hpq, hr⟩
    · rw [hr] at h
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hst, hbv, hrr⟩ | ⟨x, hst, rfl⟩ |
          ⟨g', as', vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g', as', vs, x, hi, ha, hc, rfl⟩
      · have hinv₁ : SInv S e₁ := sinv_bind hS hb hs hinv hbv fun ty g' hi => by
          obtain ⟨_, hv, -⟩ := hstep_constRef' hst hi
          injection hv
        obtain ⟨ho, hinv₂⟩ := body_rw hCL hS hb rest hl' hinv₁ hrr
        exact ⟨.step hst hbv ho, hinv₂⟩
      · exact ⟨.halt hst, fun _ _ h => by cases h⟩
      · have hinv₁ : SInv S e₁ := sinv_bind hS hb hs hinv hbv fun ty g'' h' => by rw [hi] at h'; cases h'
        obtain ⟨ho, hinv₂⟩ := body_rw hCL hS hb rest hl' hinv₁ hrr
        exact ⟨.call (hSyn_call.mpr hi) ha hc hbv ho, hinv₂⟩
      · exact ⟨.callHalt (hSyn_call.mpr hi) ha hc, fun _ _ h => by cases h⟩
    · rw [hr] at h
      obtain ⟨hqm, hqo, x, hax, hxS⟩ := pick_spec hpq
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hst, hbv, hrr⟩ | ⟨x', hst, rfl⟩ |
          ⟨g', as', vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g', as', vs, x', hi, ha, hc, rfl⟩
      · exact (hstep_not_call hst).elim
      · exact (hstep_not_call hst).elim
      · simp only [HInst.base.injEq, Inst.call.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        have hvx : vs[q.fn.arg]? = some (.cref q.ty q.g []) := by
          obtain ⟨w, hw, hev⟩ := AggAlias.mapM_getElem? (H.evalOp e) ha hax
          rcases hinv _ hxS with h0 | h0
          · simp [H.evalOp, h0] at hev
          · simp only [H.evalOp, h0, Option.some.injEq] at hev
            rw [hw, hev]
        have hc' : C q.fn.orig vs st (.ret rs st₁) := hCL q hqm vs st _ hvx hc
        have hinv₁ : SInv S e₁ := sinv_bind hS hb hs hinv hbv fun ty g'' h' => by rw [hsi] at h'; cases h'
        obtain ⟨ho, hinv₂⟩ := body_rw hCL hS hb rest hl' hinv₁ hrr
        rw [← hqo] at hsi
        exact ⟨.call (hSyn_call.mpr hsi) ha hc' hbv ho, hinv₂⟩
      · simp only [HInst.base.injEq, Inst.call.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        have hvx : vs[q.fn.arg]? = some (.cref q.ty q.g []) := by
          obtain ⟨w, hw, hev⟩ := AggAlias.mapM_getElem? (H.evalOp e) ha hax
          rcases hinv _ hxS with h0 | h0
          · simp [H.evalOp, h0] at hev
          · simp only [H.evalOp, h0, Option.some.injEq] at hev
            rw [hw, hev]
        have hc' : C q.fn.orig vs st (.halt x') := hCL q hqm vs st _ hvx hc
        rw [← hqo] at hsi
        exact ⟨.callHalt (hSyn_call.mpr hsi) ha hc', fun _ _ h => by cases h⟩


theorem block_rwFunc {f : HFunc} {cs : List Site} {id : Nat} {b' : HBlock}
    (h : hSyn.block? (rwFunc cs f) id = some b') :
    ∃ b, hSyn.block? f id = some b ∧ b ∈ f.blocks ∧ b' = { b with body := b.body.map (rwStmt cs (statics f)) } := by
  simp only [Syn.block?, hSyn, rwFunc] at h ⊢
  rw [List.find?_map] at h
  cases hf : f.blocks.find? (fun b => b.id == id) with
  | none => simp [Function.comp_def, hf] at h
  | some b =>
    refine ⟨b, rfl, List.mem_of_find?_eq_some hf, ?_⟩
    simp only [Function.comp_def, hf, Option.map_some, Option.some.injEq] at h
    exact h.symm

/-- A block of the rewritten function is a block of `f`. -/
theorem oneBlock_rw {C : CallRel (HLang c I)} {f : HFunc} {cs : List Site} (hCL : CLhyp C cs) {s : (HLang c I).BState}
    {n : Next (HLang c I)} (h : OneBlock (HLang c I) C (rwFunc cs f) s n) (hinv : SInv (statics f) s.1) :
    OneBlock (HLang c I) C f s n ∧ ∀ t, n = .next t → SInv (statics f) t.1 := by
  have hS : ∀ q ∈ statics f, OnlyDef f q.1 q.2.1 q.2.2 := fun q hq => onlyDef_of_mem hq
  obtain ⟨env, prev, id, st⟩ := s
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hbf, hbm, rfl⟩ := block_rwFunc hb
    have he' : H.enter c.structs env prev b = _ := (enter_eq c I env prev b).symm ▸ he
    have hinv₁ := sinv_enter hS hbm hinv he'
    obtain ⟨ho, hinv₂⟩ := body_rw hCL hS hbm b.body (fun s hs => hs) hinv₁ hbody
    exact ⟨.goto hbf he ho ht, fun t ht' => by cases ht'; exact hinv₂ _ _ rfl⟩
  | ret hb he hbody ht =>
    obtain ⟨b, hbf, hbm, rfl⟩ := block_rwFunc hb
    have he' : H.enter c.structs env prev b = _ := (enter_eq c I env prev b).symm ▸ he
    have hinv₁ := sinv_enter hS hbm hinv he'
    obtain ⟨ho, -⟩ := body_rw hCL hS hbm b.body (fun s hs => hs) hinv₁ hbody
    exact ⟨.ret hbf he ho ht, fun t ht' => by cases ht'⟩
  | halt hb he hbody ht =>
    obtain ⟨b, hbf, hbm, rfl⟩ := block_rwFunc hb
    have he' : H.enter c.structs env prev b = _ := (enter_eq c I env prev b).symm ▸ he
    have hinv₁ := sinv_enter hS hbm hinv he'
    obtain ⟨ho, -⟩ := body_rw hCL hS hbm b.body (fun s hs => hs) hinv₁ hbody
    exact ⟨.halt hbf he ho ht, fun t ht' => by cases ht'⟩
  | bodyHalt hb he hbody =>
    obtain ⟨b, hbf, hbm, rfl⟩ := block_rwFunc hb
    have he' : H.enter c.structs env prev b = _ := (enter_eq c I env prev b).symm ▸ he
    have hinv₁ := sinv_enter hS hbm hinv he'
    obtain ⟨ho, -⟩ := body_rw hCL hS hbm b.body (fun s hs => hs) hinv₁ hbody
    exact ⟨.bodyHalt hbf he ho, fun t ht' => by cases ht'⟩

theorem execBlocks_rw {C : CallRel (HLang c I)} {f : HFunc} {cs : List Site} (hCL : CLhyp C cs)
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C (rwFunc cs f) s o)
    (hinv : SInv (statics f) s.1) : ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    obtain ⟨ho, hn⟩ := oneBlock_rw hCL h₁ hinv
    exact .next ho (ih (hn _ rfl))
  | done h₁ => exact .done (oneBlock_rw hCL h₁ hinv).1

/-- **The rewritten caller is the caller**, when the table answers the clones' calls as the originals'. -/
theorem execFunc_rw {C : CallRel (HLang c I)} {f : HFunc} {cs : List Site} (hCL : CLhyp C cs) {args : List H.Val}
    {st : H.State} {o : (HLang c I).FO} (h : ExecFuncO (HLang c I) C (rwFunc cs f) args st o) :
    ExecFuncO (HLang c I) C f args st o := by
  obtain ⟨e', env, he', hp, hr⟩ := h
  cases hf : f.blocks with
  | nil => simp [rwFunc, hf, hSyn] at he'
  | cons e rest =>
    have he'' : { e with body := e.body.map (rwStmt cs (statics f)) } = e' := by
      change (rwFunc cs f).blocks.head? = some e' at he'
      simpa [rwFunc, hf] using he'
    subst he''
    refine ⟨e, env, by simp [hSyn, hf], hp, ?_⟩
    exact execBlocks_rw hCL hr (sinv_params (fun q hq => onlyDef_of_mem hq) hp)

end sim

end Fe.Sonatina.Stage3.Place.ConstRef
