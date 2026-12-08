import Fe.Sonatina.Cfg.DefinedH
import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.Steps.SchemasPair

/-!
# Static references (`s3/constref`)

A *static reference* is a variable that one statement defines and that statement is `const.ref $g`, or a `const.proj`/`const.index`
of a static reference at immediate indices: it holds, whenever it holds anything, `cref ty g path`, the path read off the statements
(`FoldRules.SRInv`: the point invariant, kept through a block entry (`srinv_enter`), a statement (`srinv_ok`, `srinv_call`) and the
parameters (`srinv_params`), with no dominance: the variable is written by its one statement only).  The table of a function is
`SccpLoad.refsOf`.  `sccp_fold`'s check (`FoldRules`, `SccpLoad`) and the dead code check (`AdceH`, a dead `const.load` of a static
reference) read them, with the lemmas of the clone (`ConstRef`) and of the leaves (`MemLeg`) they use.
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- A `mapM` in `Option` of a nonempty list. -/
theorem mapM_cons_some {α β : Type} (f : α → Option β) (a : α) (as : List α) (bs : List β) :
    (a :: as).mapM f = some bs ↔ ∃ b bs', f a = some b ∧ as.mapM f = some bs' ∧ bs = b :: bs' := by
  rw [List.mapM_cons]
  cases hf : f a with
  | none => simp
  | some b =>
    cases hr : as.mapM f with
    | none => simp
    | some bs' =>
      change some (b :: bs') = some bs ↔ _
      simp only [Option.some.injEq]
      constructor
      · intro h; exact ⟨b, bs', rfl, rfl, h.symm⟩
      · rintro ⟨b₂, bs₂, h1, h2, h3⟩
        cases h1; cases h2; exact h3.symm

end Fe.Sonatina.Stage3.Place.MemLeg

namespace Fe.Sonatina.Stage3.Place.ConstRef

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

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

theorem bindVals_single_get {structs : List (String × List Ty)} {e e₁ : HEnv} {x : Nat} {w : Ty} {val : H.Val}
    (h : H.bindVals structs e [(x, w)] [val] = some e₁) : e₁[x]? = some val := by
  unfold H.bindVals at h
  split at h
  · cases h
    simp [insert_get]
  · cases h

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

end sim

end Fe.Sonatina.Stage3.Place.ConstRef

namespace Fe.Sonatina.Stage3.Place.FoldRules

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.ConstRef

/-! ## Static references -/

/-- What a static reference holds: the type it points to, the global and the path into its initializer. -/
structure SRef where
  ty : Ty
  g : String
  path : List Nat
  deriving Repr, DecidableEq

/-- A static variable, its reference and the statement that defines it. -/
structure SEntry where
  x : Nat
  r : SRef
  s : HStmt
  deriving Repr, DecidableEq

/-- An immediate index, as `const.proj` reads it. -/
def immIdx : Operand → Option Nat
  | .imm b n => H.Val.nonnegIdx (.int b n)
  | _ => none

/-- The reference the statement `s` defines, from the static references `S` of its operands. -/
def staticOf (structs : List (String × List Ty)) (S : List SEntry) (s : HStmt) : Option SRef :=
  match s.dsts, s.inst with
  | [_], .constRef ty g => some ⟨ty, g, []⟩
  | [_], .constProj bty (.var b) idxs =>
    match S.find? (·.x == b), idxs.mapM immIdx with
    | some q, some ks =>
      if q.r.ty = bty ∧ ks ≠ [] then (constProjTy structs bty ks).map fun fty => ⟨fty, q.r.g, q.r.path ++ ks⟩ else none
    | _, _ => none
  | [_], .constIndex bty (.var b) (.imm _ n) =>
    match S.find? (·.x == b) with
    | some q =>
      if q.r.ty = bty then
        match bty with
        | .array elem _ => some ⟨elem, q.r.g, q.r.path ++ [n]⟩
        | _ => none
      else none
    | none => none
  | _, _ => none

/-- Nothing but the statement `s` defines `x` in `f`: not a parameter, not a phi, and each statement that defines it is `s`. -/
def OnlyDefS (f : HFunc) (x : Nat) (s : HStmt) : Prop :=
  (∀ d ∈ f.params, d.1 ≠ x) ∧ ∀ b ∈ f.blocks, (∀ φ ∈ b.phis, φ.dst ≠ x) ∧ ∀ s' ∈ b.body, (∀ d ∈ s'.dsts, d.1 ≠ x) ∨ s' = s

instance (f : HFunc) (x : Nat) (s : HStmt) : Decidable (OnlyDefS f x s) := by
  unfold OnlyDefS; infer_instance

/-- What the proofs use of a table `S`: each entry is defined by one statement of `f`, of one destination, which nothing else defines, and the
    reference is what the statement gives from the table. -/
def StaticWf (f : HFunc) (structs : List (String × List Ty)) (S : List SEntry) : Prop :=
  ∀ q ∈ S, OnlyDefS f q.x q.s ∧ (∃ b ∈ f.blocks, q.s ∈ b.body) ∧ (∃ w, q.s.dsts = [(q.x, w)]) ∧
    staticOf structs S q.s = some q.r

/-- `StaticWf` as a boolean. -/
def staticWfB (f : HFunc) (structs : List (String × List Ty)) (S : List SEntry) : Bool :=
  S.all fun q => decide (OnlyDefS f q.x q.s) && f.blocks.any (fun b => b.body.any fun s' => decide (s' = q.s)) &&
    (match q.s.dsts with | [(y, _)] => y == q.x | _ => false) && decide (staticOf structs S q.s = some q.r)

theorem staticWf_of {f : HFunc} {structs : List (String × List Ty)} {S : List SEntry} (h : staticWfB f structs S = true) :
    StaticWf f structs S := by
  intro q hq
  have h1 := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
  obtain ⟨⟨⟨hod, b, hb, s', hs', hse⟩, hd⟩, hst⟩ := h1
  refine ⟨hod, ⟨b, hb, by rw [← hse]; exact hs'⟩, ?_, hst⟩
  rcases hds : q.s.dsts with _ | ⟨⟨y, w⟩, _ | ⟨_, _⟩⟩ <;> simp only [hds] at hd
  · cases hd
  · simp only [beq_iff_eq] at hd
    exact ⟨w, by rw [hd]⟩
  · cases hd

/-- The table the compiler's order of definitions gives: each static statement, in the order of the blocks, from the entries before it
    (an untrusted inference: `staticWfB` checks it). -/
def inferRefs (structs : List (String × List Ty)) (f : HFunc) : List SEntry :=
  f.blocks.foldl (fun acc b => b.body.foldl (fun acc s =>
    match s.dsts with
    | [(x, _)] =>
      match staticOf structs acc s with
      | some r => if decide (OnlyDefS f x s) then acc ++ [⟨x, r, s⟩] else acc
      | none => acc
    | _ => acc) acc) []

/-- The variables of `S` hold nothing or their reference. -/
def SRInv (S : List SEntry) (e : HEnv) : Prop :=
  ∀ q ∈ S, e[q.x]? = none ∨ e[q.x]? = some (.cref q.r.ty q.r.g q.r.path)

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

theorem mapM_immIdx {env : HEnv} : ∀ {idxs : List Operand} {ks : List Nat}, idxs.mapM immIdx = some ks →
    ∃ is, idxs.mapM (H.evalOp env) = some is ∧ is.mapM H.Val.nonnegIdx = some ks
  | [], ks, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | o :: os, ks, h => by
    obtain ⟨k, ks', hk, hks, rfl⟩ := (MemLeg.mapM_cons_some immIdx o os ks).mp h
    obtain ⟨is, his, hn⟩ := mapM_immIdx (env := env) hks
    cases o with
    | var x => simp [immIdx] at hk
    | imm b n =>
      simp only [immIdx] at hk
      refine ⟨.int b n :: is, ?_, ?_⟩
      · simp [List.mapM_cons, H.evalOp, his]
      · simp [List.mapM_cons, hk, hn]

theorem stepInst_constProj_ok {e : HEnv} {st st₁ : H.State} {baseTy : Ty} {base : Operand} {idxs : List Operand}
    {vals : List H.Val} (h : H.stepInst c I e st (.constProj baseTy base idxs) = .ok vals st₁) :
    ∃ vty g path is ks fty, H.evalOp e base = some (.cref vty g path) ∧ idxs.mapM (H.evalOp e) = some is ∧
      is.mapM H.Val.nonnegIdx = some ks ∧ ks ≠ [] ∧ vty = baseTy ∧ H.constProjTy c.structs baseTy ks = some fty ∧
      vals = [.cref fty g (path ++ ks)] ∧ st₁ = st := by
  simp only [H.stepInst] at h
  split at h
  · next vty g path is hb his =>
    split at h
    · cases h
    · next ks hks =>
      split at h
      · cases h
      · next hne =>
        split at h
        · cases h
        · next hvty =>
          split at h
          · next fty hfty =>
            cases h
            exact ⟨vty, g, path, is, ks, fty, hb, his, hks, by simpa using hne, by simpa using hvty, hfty, rfl, rfl⟩
          · cases h
  · cases h

theorem stepInst_constIndex_ok {e : HEnv} {st st₁ : H.State} {baseTy : Ty} {base idx : Operand} {vals : List H.Val}
    (h : H.stepInst c I e st (.constIndex baseTy base idx) = .ok vals st₁) :
    ∃ vty g path i elem n, H.evalOp e base = some (.cref vty g path) ∧ H.evalOp e idx = some i ∧
      vty = baseTy ∧ baseTy = .array elem n ∧ vals = [.cref elem g (path ++ [st.word i])] ∧ st₁ = st := by
  cases baseTy with
  | array elem n =>
    simp only [H.stepInst] at h
    split at h
    · next vty g path i hb hi =>
      split at h
      · cases h
      · next hsc =>
        split at h
        · cases h
        · next hvty =>
          cases h
          exact ⟨vty, g, path, i, elem, n, hb, hi, by simpa using hvty, rfl, rfl, rfl⟩
    · cases h
  | _ =>
    simp only [H.stepInst] at h
    split at h
    · split at h <;> (try split at h) <;> cases h
    · cases h

/-- **What a static statement gives.**  The statement `s` that defines a reference from the table `S` gives `cref` of it, at any
    environment where the variables of `S` hold nothing or their references. -/
theorem staticOf_step {structs : List (String × List Ty)} (hstr : c.structs = structs) {S : List SEntry} {e : HEnv}
    {st st₁ : H.State} {s : HStmt} {r : SRef} {vals : List H.Val} (hinv : SRInv S e) (h : staticOf structs S s = some r)
    (hst : HStep c I e st s (.ok vals st₁)) : vals = [.cref r.ty r.g r.path] := by
  obtain ⟨ds, inst⟩ := s
  unfold staticOf at h
  simp only at h
  split at h
  · next ty g =>
    cases h
    obtain ⟨st', hr, -⟩ := hstep_constRef hst
    injection hr
  · next bty b idxs =>
    cases hq : S.find? (·.x == b) with
    | none => simp [hq] at h
    | some q =>
      cases hks : idxs.mapM immIdx with
      | none => simp [hq, hks] at h
      | some ks =>
        simp only [hq, hks] at h
        split at h
        · next hc =>
          cases hf : H.constProjTy structs bty ks with
          | none => simp [hf] at h
          | some fty =>
            simp only [hf, Option.map_some, Option.some.injEq] at h
            subst h
            cases hst with
            | ok hi =>
              obtain ⟨vty, g, path, is, ks', fty', hb, his, hks', hne, hvty, hfty, hv, -⟩ := stepInst_constProj_ok hi
              have hqx : q.x = b := by simpa using List.find?_some hq
              have hqm := List.mem_of_find?_eq_some hq
              obtain ⟨is₀, his₀, hn₀⟩ := mapM_immIdx (env := e) hks
              rw [his₀] at his
              cases his
              rw [hn₀] at hks'
              cases hks'
              rw [hstr, hf] at hfty
              cases hfty
              rcases hinv q hqm with h0 | h0
              · simp [H.evalOp] at hb
                rw [hqx] at h0
                rw [h0] at hb
                cases hb
              · simp only [H.evalOp] at hb
                rw [hqx] at h0
                rw [h0] at hb
                cases hb
                exact hv
            | alloca hs => cases hs
            | objAlloc hs => cases hs
            | malloc hs => cases hs
        · cases h
  · next bty b bits n =>
    cases hq : S.find? (·.x == b) with
    | none => simp [hq] at h
    | some q =>
      simp only [hq] at h
      split at h
      · next hc =>
        cases bty with
        | array elem len =>
          simp only [Option.some.injEq] at h
          subst h
          cases hst with
          | ok hi =>
            obtain ⟨vty, g, path, i, elem', n', hb, hi', hvty, hbt, hv, -⟩ := stepInst_constIndex_ok hi
            have hqx : q.x = b := by simpa using List.find?_some hq
            have hqm := List.mem_of_find?_eq_some hq
            simp only [H.evalOp, Option.some.injEq] at hi'
            subst hi'
            injection hbt with he' hn'
            subst he'
            rcases hinv q hqm with h0 | h0
            · rw [hqx] at h0
              simp [H.evalOp, h0] at hb
            · rw [hqx] at h0
              simp only [H.evalOp, h0, Option.some.injEq, H.Val.cref.injEq] at hb
              obtain ⟨rfl, rfl, rfl⟩ := hb
              simp only [hv, H.State.word, H.Val.word]
          | alloca hs => cases hs
          | objAlloc hs => cases hs
          | malloc hs => cases hs
        | _ => simp at h
      · cases h
  · cases h

theorem staticOf_not_call {structs : List (String × List Ty)} {S : List SEntry} {s : HStmt} {g : String}
    {as : List Operand} (h : s.inst = .base (.call g as)) : staticOf structs S s = none := by
  obtain ⟨ds, inst⟩ := s
  simp only at h
  subst h
  simp [staticOf]

/-- Binding the destinations of a statement of `f` that gives its values keeps `SRInv`: the one statement that writes a static
    variable gives its reference. -/
theorem srinv_ok {structs : List (String × List Ty)} (hstr : c.structs = structs) {f : HFunc} {S : List SEntry}
    (hW : StaticWf f structs S) {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {e e₁ : HEnv}
    {st st₁ : H.State} {vals : List H.Val} (hinv : SRInv S e) (hst : HStep c I e st s (.ok vals st₁))
    (hbv : H.bindVals structs e s.dsts vals = some e₁) : SRInv S e₁ := by
  intro q hq
  by_cases hx : ∀ d ∈ s.dsts, d.1 ≠ q.x
  · rw [bindVals_frame hbv hx]
    exact hinv q hq
  · obtain ⟨hod, -, ⟨w, hd⟩, hst'⟩ := hW q hq
    rcases (hod.2 b hb).2 s hs with h | hse
    · exact absurd h hx
    · rw [hse] at hst hbv
      have hv := staticOf_step hstr hinv hst' hst
      rw [hd, hv] at hbv
      exact .inr (bindVals_single_get hbv)

/-- A call writes no static variable. -/
theorem srinv_call {structs : List (String × List Ty)} {f : HFunc} {S : List SEntry} (hW : StaticWf f structs S)
    {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {e e₁ : HEnv} {rs : List H.Val} {g : String}
    {as : List Operand} (hinv : SRInv S e) (hi : s.inst = .base (.call g as))
    (hbv : H.bindVals structs e s.dsts rs = some e₁) : SRInv S e₁ := by
  intro q hq
  by_cases hx : ∀ d ∈ s.dsts, d.1 ≠ q.x
  · rw [bindVals_frame hbv hx]
    exact hinv q hq
  · obtain ⟨hod, -, -, hst'⟩ := hW q hq
    rcases (hod.2 b hb).2 s hs with h | hse
    · exact absurd h hx
    · rw [hse] at hi
      rw [staticOf_not_call hi] at hst'
      cases hst'

/-- Entering a block keeps `SRInv`: no phi defines a static variable. -/
theorem srinv_enter {structs : List (String × List Ty)} {f : HFunc} {S : List SEntry} (hW : StaticWf f structs S)
    {b : HBlock} (hb : b ∈ f.blocks) {e e₁ : HEnv} {prev : Option Nat} (hinv : SRInv S e)
    (h : H.enter structs e prev b = some e₁) : SRInv S e₁ := by
  intro q hq
  rw [enter_phiVals] at h
  obtain ⟨vals, -, hbv⟩ := Option.bind_eq_some_iff.mp h
  rw [bindVals_frame hbv (k := q.x) (fun d hd => ?_)]
  · exact hinv q hq
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact ((hW q hq).1.2 b hb).1 φ hφ

/-- The parameters bound at a call hold none of the static variables. -/
theorem srinv_params {structs : List (String × List Ty)} {f : HFunc} {S : List SEntry} (hW : StaticWf f structs S)
    {env : HEnv} {args : List H.Val} (h : H.bindVals structs {} f.params args = some env) : SRInv S env := by
  intro q hq
  rw [bindVals_frame h (k := q.x) ((hW q hq).1.1)]
  exact .inl rfl

end sim

end Fe.Sonatina.Stage3.Place.FoldRules

namespace Fe.Sonatina.Stage3.Place.SccpLoad

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.FoldRules (SEntry StaticWf inferRefs staticWfB)

/-- The static references of `f`: the table `FoldRules.inferRefs` reads, if `staticWfB` accepts it, and none otherwise. -/
def refsOf (structs : List (String × List Ty)) (f : HFunc) : List SEntry :=
  let S := inferRefs structs f
  if staticWfB f structs S then S else []

/-- `refsOf` is a table the proofs can use. -/
theorem refsOf_wf (structs : List (String × List Ty)) (f : HFunc) : StaticWf f structs (refsOf structs f) := by
  unfold refsOf
  simp only
  split
  · next h => exact FoldRules.staticWf_of h
  · intro q hq
    cases hq

end Fe.Sonatina.Stage3.Place.SccpLoad
