import Fe.Sonatina.Stage3.Steps.ConstRefSites

/-!
# The recognisers and obligations of the folds of `sccp_fold` (`s3/constref`)

Two rules of the fold of `sccp`, stated as the obligations the alias layer takes (`AggAlias.hid_extract`'s shape: the statement that
defines the value gives the alias's value):

* **R2, a static `const.load`** (`foldLoad`, `hid_constLoad`).  A *static reference* is a variable that one statement defines and that
  statement is `const.ref $g`, or a `const.proj`/`const.index` of a static reference at immediate indices: it holds, whenever it
  holds anything, `cref ty g path`, the path read off the statements (`SRInv`: the point invariant, kept through a block entry
  (`srinv_enter`), a statement (`srinv_ok`, `srinv_call`) and the parameters (`srinv_params`), with no dominance: the
  variable is written by its one statement only).  `foldLoad` follows the path through the global's initializer
  (`evalConstPath`, `ginitToVal`, H's own functions) and returns the immediate it reads; an index at or past an array's length is
  `ub` in H and is not folded, nor is a leaf that is not an integer.  `hid_constLoad`: if `v = const.load x` steps to `vals`, then
  `vals = [w]` and the immediate evaluates to `w`.
* **R3, the identities** (`identityOf`, `hid_identity`), below.
-/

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

/-! ## R2: the load of a static reference -/

/-- An integer value as the immediate that evaluates to it. -/
def valImm : H.Val → Option Operand
  | .int b n => some (.imm b n)
  | _ => none

/-- The immediate a `const.load` of the static reference `x` at the type `ty` reads: the leaf of the global's initializer at the
    path, an integer.  `none` if `x` is no static reference, at another type, the global is not there, the path runs out of an array
    (`ub` in H) or does not fit the initializer, or the leaf is no integer. -/
def foldLoad (structs : List (String × List Ty)) (globals : List HGlobal) (S : List SEntry) (x : Nat) (ty : Ty) :
    Option Operand :=
  match S.find? (·.x == x) with
  | some q =>
    if q.r.ty = ty then
      match globals.find? (·.name == q.r.g) with
      | some gl =>
        match H.evalConstPath structs gl.ty gl.init q.r.path with
        | .ok leafTy leafInit =>
          if leafTy = ty then (H.ginitToVal structs H.sizeFuel leafTy leafInit).bind valImm else none
        | _ => none
      | none => none
    else none
  | none => none

theorem stepInst_constLoad_ok {e : HEnv} {st st₁ : H.State} {ty : Ty} {ref : Operand} {vals : List H.Val}
    (h : H.stepInst c I e st (.constLoad ty ref) = .ok vals st₁) :
    ∃ vty g path gl leafTy leafInit v, H.evalOp e ref = some (.cref vty g path) ∧ vty = ty ∧ c.global? g = some gl ∧
      H.evalConstPath c.structs gl.ty gl.init path = .ok leafTy leafInit ∧ leafTy = ty ∧
      H.ginitToVal c.structs H.sizeFuel leafTy leafInit = some v ∧ vals = [v] ∧ st₁ = st := by
  simp only [H.stepInst] at h
  split at h
  · next vty g path hr =>
    split at h
    · cases h
    · next hvty =>
      split at h
      · cases h
      · split at h
        · next gl hgl =>
          split at h
          · cases h
          · cases h
          · next leafTy leafInit hpath =>
            split at h
            · next hleaf =>
              split at h
              · next v hv =>
                cases h
                exact ⟨vty, g, path, gl, leafTy, leafInit, v, hr, by simpa using hvty, hgl, hpath, by simpa using hleaf, hv, rfl, rfl⟩
              · cases h
            · cases h
        · cases h
  · cases h

/-- **R2's obligation.**  If `v = const.load x` steps to `vals` where `x` is a static reference that `foldLoad` reads, then the
    value is the immediate it computed. -/
theorem hid_constLoad {structs : List (String × List Ty)} {globals : List HGlobal} (hstr : c.structs = structs)
    (hglob : c.globals = globals) {S : List SEntry} {e : HEnv} {st st₁ : H.State} {ds : List (Nat × Ty)} {x : Nat}
    {ty : Ty} {vals : List H.Val} {o : Operand} (hinv : SRInv S e) (hrec : foldLoad structs globals S x ty = some o)
    (hst : HStep c I e st ⟨ds, .constLoad ty (.var x)⟩ (.ok vals st₁)) : ∃ w, vals = [w] ∧ H.evalOp e o = some w := by
  unfold foldLoad at hrec
  cases hq : S.find? (·.x == x) with
  | none => simp [hq] at hrec
  | some q =>
    simp only [hq] at hrec
    split at hrec
    · next hty =>
      cases hgl : globals.find? (·.name == q.r.g) with
      | none => simp [hgl] at hrec
      | some gl =>
        simp only [hgl] at hrec
        cases hpath : H.evalConstPath structs gl.ty gl.init q.r.path with
        | invalid => simp [hpath] at hrec
        | oob => simp [hpath] at hrec
        | ok leafTy leafInit =>
          simp only [hpath] at hrec
          split at hrec
          · next hleaf =>
            cases hv : H.ginitToVal structs H.sizeFuel leafTy leafInit with
            | none => simp [hv] at hrec
            | some v =>
              simp only [hv, Option.bind_some] at hrec
              cases hst with
              | ok hi =>
                obtain ⟨vty, g, path, gl', leafTy', leafInit', v', hr, hvty, hgl', hpath', hleaf', hv', hvals, -⟩ :=
                  stepInst_constLoad_ok hi
                have hqx : q.x = x := by simpa using List.find?_some hq
                have hqm := List.mem_of_find?_eq_some hq
                rcases hinv q hqm with h0 | h0
                · rw [hqx] at h0
                  simp [H.evalOp, h0] at hr
                · rw [hqx] at h0
                  simp only [H.evalOp, h0, Option.some.injEq, H.Val.cref.injEq] at hr
                  obtain ⟨rfl, rfl, rfl⟩ := hr
                  simp only [H.Ctx.global?, hglob] at hgl'
                  rw [hgl] at hgl'
                  cases hgl'
                  rw [hstr, hpath] at hpath'
                  cases hpath'
                  rw [hstr, hv] at hv'
                  cases hv'
                  cases v <;> simp only [valImm, Option.some.injEq] at hrec
                  · subst hrec
                    exact ⟨_, hvals, rfl⟩
                  all_goals cases hrec
              | alloca hs => cases hs
              | objAlloc hs => cases hs
              | malloc hs => cases hs
          · cases hrec
    · cases hrec

/-! ## R3: the identities -/

/-- The values of the environment fit the declared types `tys` (`EnvFits` for `tys := declsOf f`). -/
def FitAt (tys : Nat → Option Ty) (structs : List (String × List Ty)) (e : HEnv) : Prop :=
  ∀ x t v, tys x = some t → e[x]? = some v → v.fitsIn structs t = true

/-- A value that fits `iN`, `N ≠ 256`, is the integer of that width. -/
theorem fit_int {structs : List (String × List Ty)} {n : Nat} {v : H.Val} (h : v.fitsIn structs (.int n) = true)
    (hn : n ≠ 256) : ∃ k, v = .int n k ∧ k < 2 ^ n := by
  cases v with
  | int bits k =>
    simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hk⟩ := h
    exact ⟨k, rfl, hk⟩
  | ptr b o =>
    simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq] at h
    exact absurd h.1 hn
  | agg fs => simp [H.Val.fitsIn, Ty.fieldTys] at h
  | cref ty g path => simp [H.Val.fitsIn] at h

/-- A value that fits `i256` is an integer of 256 bits or a pointer. -/
theorem fit_int256 {structs : List (String × List Ty)} {v : H.Val} (h : v.fitsIn structs (.int 256) = true) :
    (∃ k, v = .int 256 k ∧ k < 2 ^ 256) ∨ (∃ b o, v = .ptr b o ∧ o < 2 ^ 256) := by
  cases v with
  | int bits k =>
    simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hk⟩ := h
    exact .inl ⟨k, rfl, hk⟩
  | ptr b o =>
    simp only [H.Val.fitsIn, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .inr ⟨b, o, rfl, h.2⟩
  | agg fs => simp [H.Val.fitsIn, Ty.fieldTys] at h
  | cref ty g path => simp [H.Val.fitsIn] at h

theorem wrap_of_lt {n k : Nat} (h : k < 2 ^ n) : wrap n (k : Int) = k := by
  unfold wrap
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h)]
  rfl

theorem binVal_int {st : H.State} {op : BinOp} (hop : op.generic = false) {n a b : Nat} :
    H.binVal st op (.int n a) (.int n b) = some (.int n (op.eval n a b)) := by
  simp [H.binVal, hop, H.Val.bits]

theorem stepInst_bin_ok {e : HEnv} {st st₁ : H.State} {op : BinOp} {a b : Operand} {vals : List H.Val} :
    H.stepInst c I e st (.base (.bin op a b)) = .ok vals st₁ ↔
      ∃ x y v, H.evalOp e a = some x ∧ x.isScalar = true ∧ H.evalOp e b = some y ∧ y.isScalar = true ∧
        H.binVal st op x y = some v ∧ vals = [v] ∧ st₁ = st := by
  simp only [H.stepInst]
  cases ha : H.evalOp e a with
  | none => simp
  | some x =>
    cases hx : x.isScalar with
    | false => simp [hx]
    | true =>
      cases hb : H.evalOp e b with
      | none => simp [hx]
      | some y =>
        cases hy : y.isScalar with
        | false => simp [hx, hy]
        | true =>
          cases hv : H.binVal st op x y with
          | none => simp [hx, hy, hv]
          | some v =>
            simp [hx, hy, hv]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩

/-- The operand a binary operation of `a` and `b` equals, whatever the operands hold, when each variable operand is declared an integer
    of the width of the immediate beside it.  At 256 bits a variable may hold a pointer (`Val.fitsIn (.ptr ..) (.int 256)`), and
    `binVal` keeps its origin for `add` only (`ptrBin`): the others give the integer of its word, which is not the pointer.
    So `mul x 0` (the integer 0 in either case) and `add x 0` (a pointer stays a pointer) are exact at every width, and `mul x 1`
    and `shl 0 x` only below 256 bits, where a value is an integer. -/
def identityBin (tys : Nat → Option Ty) (op : BinOp) (a b : Operand) : Option Operand :=
  match op, a, b with
  | .mul, .var x, .imm n 1 => if tys x = some (.int n) ∧ n ≠ 256 then some (.var x) else none
  | .mul, .imm n 1, .var x => if tys x = some (.int n) ∧ n ≠ 256 then some (.var x) else none
  | .mul, .var x, .imm n 0 => if tys x = some (.int n) then some (.imm n 0) else none
  | .mul, .imm n 0, .var x => if tys x = some (.int n) then some (.imm n 0) else none
  | .add, .var x, .imm n 0 => if tys x = some (.int n) then some (.var x) else none
  | .add, .imm n 0, .var x => if tys x = some (.int n) then some (.var x) else none
  | .shl, .imm n 0, .var x => if tys x = some (.int n) ∧ n ≠ 256 then some (.var x) else none
  | _, _, _ => none

theorem binVal_mul_one {st : H.State} {structs : List (String × List Ty)} {n : Nat} {x : H.Val}
    (hx : x.fitsIn structs (.int n) = true) (hn : n ≠ 256) :
    H.binVal st .mul x (.int n 1) = some x ∧ H.binVal st .mul (.int n 1) x = some x := by
  obtain ⟨k, rfl, hk⟩ := fit_int hx hn
  have h1 : (BinOp.mul).eval n k 1 = k := by
    simp only [BinOp.eval, Nat.cast_one, mul_one]
    exact wrap_of_lt hk
  have h2 : (BinOp.mul).eval n 1 k = k := by
    simp only [BinOp.eval, Nat.cast_one, one_mul]
    exact wrap_of_lt hk
  exact ⟨by rw [binVal_int (by rfl), h1], by rw [binVal_int (by rfl), h2]⟩

theorem binVal_mul_zero {st : H.State} {structs : List (String × List Ty)} {n : Nat} {x : H.Val}
    (hx : x.fitsIn structs (.int n) = true) :
    H.binVal st .mul x (.int n 0) = some (.int n 0) ∧ H.binVal st .mul (.int n 0) x = some (.int n 0) := by
  by_cases hn : n = 256
  · subst hn
    rcases fit_int256 hx with ⟨k, rfl, hk⟩ | ⟨b, o, rfl, ho⟩
    · exact ⟨by rw [binVal_int (by rfl)]; simp [BinOp.eval, wrap], by rw [binVal_int (by rfl)]; simp [BinOp.eval, wrap]⟩
    · constructor
      · simp [H.binVal, H.Val.bits, H.ptrBin, BinOp.eval, BinOp.generic, wrap]
      · simp [H.binVal, H.Val.bits, H.ptrBin, BinOp.eval, BinOp.generic, wrap]
  · obtain ⟨k, rfl, hk⟩ := fit_int hx hn
    exact ⟨by rw [binVal_int (by rfl)]; simp [BinOp.eval, wrap], by rw [binVal_int (by rfl)]; simp [BinOp.eval, wrap]⟩

theorem binVal_add_zero {st : H.State} {structs : List (String × List Ty)} {n : Nat} {x : H.Val}
    (hx : x.fitsIn structs (.int n) = true) :
    H.binVal st .add x (.int n 0) = some x ∧ H.binVal st .add (.int n 0) x = some x := by
  by_cases hn : n = 256
  · subst hn
    rcases fit_int256 hx with ⟨k, rfl, hk⟩ | ⟨b, o, rfl, ho⟩
    · have h : (BinOp.add).eval 256 k 0 = k := by
        simp only [BinOp.eval, Nat.cast_zero, _root_.add_zero]
        exact wrap_of_lt hk
      have h' : (BinOp.add).eval 256 0 k = k := by
        simp only [BinOp.eval, Nat.cast_zero, _root_.zero_add]
        exact wrap_of_lt hk
      exact ⟨by rw [binVal_int (by rfl), h], by rw [binVal_int (by rfl), h']⟩
    · have ho' : o < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
        have : (2 : Nat) ^ 256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
          norm_num
        omega
      constructor
      · simp [H.binVal, H.Val.bits, H.ptrBin, BinOp.generic, ho']
      · simp [H.binVal, H.Val.bits, H.ptrBin, BinOp.generic, ho']
  · obtain ⟨k, rfl, hk⟩ := fit_int hx hn
    have h : (BinOp.add).eval n k 0 = k := by
      simp only [BinOp.eval, Nat.cast_zero, _root_.add_zero]
      exact wrap_of_lt hk
    have h' : (BinOp.add).eval n 0 k = k := by
      simp only [BinOp.eval, Nat.cast_zero, _root_.zero_add]
      exact wrap_of_lt hk
    exact ⟨by rw [binVal_int (by rfl), h], by rw [binVal_int (by rfl), h']⟩

theorem binVal_shl_zero {st : H.State} {structs : List (String × List Ty)} {n : Nat} {x : H.Val}
    (hx : x.fitsIn structs (.int n) = true) (hn : n ≠ 256) : H.binVal st .shl (.int n 0) x = some x := by
  obtain ⟨k, rfl, hk⟩ := fit_int hx hn
  have h : (BinOp.shl).eval n 0 k = k := by
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.pow_zero] at hk
      have : k = 0 := by omega
      subst this
      simp [BinOp.eval]
    · simp only [BinOp.eval, show ¬ (0 ≥ n) by omega, ↓reduceIte, Nat.shiftLeft_zero]
      exact wrap_of_lt hk
  rw [binVal_int (by rfl), h]

/-- **R3's obligation.**  If `v = op a b` steps to `vals`, and the recogniser, given the operands as the folds before resolved them
    (`ra` and `rb` evaluate as `a` and `b` do), says `v` is the operand `o`, then the value is the one `o` evaluates to. -/
theorem hid_identity {structs : List (String × List Ty)} {tys : Nat → Option Ty} {e : HEnv} (hfit : FitAt tys structs e)
    {st st₁ : H.State} {ds : List (Nat × Ty)} {op : BinOp} {a b ra rb : Operand} {vals : List H.Val} {o : Operand}
    (hra : H.evalOp e ra = H.evalOp e a) (hrb : H.evalOp e rb = H.evalOp e b)
    (hrec : identityBin tys op ra rb = some o) (hst : HStep c I e st ⟨ds, .base (.bin op a b)⟩ (.ok vals st₁)) :
    ∃ w, vals = [w] ∧ H.evalOp e o = some w := by
  cases hst with
  | ok hi =>
    obtain ⟨x, y, v, hxa, -, hyb, -, hv, hvals, -⟩ := stepInst_bin_ok.mp hi
    unfold identityBin at hrec
    split at hrec
    · next x₀ n =>
      split at hrec
      · next hc =>
        cases hrec
        have hx₀ : e[x₀]? = some x := hra.trans hxa
        have hy : (some (H.Val.int n 1) : Option H.Val) = some y := hrb.trans hyb
        cases hy
        rw [(binVal_mul_one (hfit x₀ _ x hc.1 hx₀) hc.2).1] at hv
        cases hv
        exact ⟨_, hvals, hx₀⟩
      · cases hrec
    · next n x₀ =>
      split at hrec
      · next hc =>
        cases hrec
        have hy₀ : e[x₀]? = some y := hrb.trans hyb
        have hx : (some (H.Val.int n 1) : Option H.Val) = some x := hra.trans hxa
        cases hx
        rw [(binVal_mul_one (hfit x₀ _ y hc.1 hy₀) hc.2).2] at hv
        cases hv
        exact ⟨_, hvals, hy₀⟩
      · cases hrec
    · next x₀ n =>
      split at hrec
      · next hc =>
        cases hrec
        have hx₀ : e[x₀]? = some x := hra.trans hxa
        have hy : (some (H.Val.int n 0) : Option H.Val) = some y := hrb.trans hyb
        cases hy
        rw [(binVal_mul_zero (hfit x₀ _ x hc hx₀)).1] at hv
        cases hv
        exact ⟨_, hvals, rfl⟩
      · cases hrec
    · next n x₀ =>
      split at hrec
      · next hc =>
        cases hrec
        have hy₀ : e[x₀]? = some y := hrb.trans hyb
        have hx : (some (H.Val.int n 0) : Option H.Val) = some x := hra.trans hxa
        cases hx
        rw [(binVal_mul_zero (hfit x₀ _ y hc hy₀)).2] at hv
        cases hv
        exact ⟨_, hvals, rfl⟩
      · cases hrec
    · next x₀ n =>
      split at hrec
      · next hc =>
        cases hrec
        have hx₀ : e[x₀]? = some x := hra.trans hxa
        have hy : (some (H.Val.int n 0) : Option H.Val) = some y := hrb.trans hyb
        cases hy
        rw [(binVal_add_zero (hfit x₀ _ x hc hx₀)).1] at hv
        cases hv
        exact ⟨_, hvals, hx₀⟩
      · cases hrec
    · next n x₀ =>
      split at hrec
      · next hc =>
        cases hrec
        have hy₀ : e[x₀]? = some y := hrb.trans hyb
        have hx : (some (H.Val.int n 0) : Option H.Val) = some x := hra.trans hxa
        cases hx
        rw [(binVal_add_zero (hfit x₀ _ y hc hy₀)).2] at hv
        cases hv
        exact ⟨_, hvals, hy₀⟩
      · cases hrec
    · next n x₀ =>
      split at hrec
      · next hc =>
        cases hrec
        have hy₀ : e[x₀]? = some y := hrb.trans hyb
        have hx : (some (H.Val.int n 0) : Option H.Val) = some x := hra.trans hxa
        cases hx
        rw [binVal_shl_zero (hfit x₀ _ y hc.1 hy₀) hc.2] at hv
        cases hv
        exact ⟨_, hvals, hy₀⟩
      · cases hrec
    · cases hrec
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs

/-! ### `trunc (zext y)` -/

/-- The value `zext y iK` gives, from `y`'s: an integer's, zero-extended. -/
def zextVal (K : Nat) : H.Val → Option H.Val
  | .int _ n => some (.int K (wrap K n))
  | _ => none

theorem stepInst_cast_ok {e : HEnv} {st st₁ : H.State} {cop : CastOp} {a : Operand} {ty : Ty} {vals : List H.Val} :
    H.stepInst c I e st (.base (.cast cop a ty)) = .ok vals st₁ ↔
      ∃ x v, H.evalOp e a = some x ∧ x.isScalar = true ∧ H.castVal st cop x ty = some v ∧ vals = [v] ∧ st₁ = st := by
  simp only [H.stepInst]
  cases ha : H.evalOp e a with
  | none => simp
  | some x =>
    cases hx : x.isScalar with
    | false => simp [hx]
    | true =>
      cases hv : H.castVal st cop x ty with
      | none => simp [hx, hv]
      | some v =>
        simp [hx, hv]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩

/-- The operand `trunc u iM` equals, when `u` is defined by `zext y iK` (the table `zdefs`: `u ↦ (y, K)`) and `y` is declared `iM`
    below 256 bits: `y`. -/
def truncZextOf (tys : Nat → Option Ty) (zdefs : Nat → Option (Nat × Nat)) (a : Operand) (M : Nat) : Option Operand :=
  match a with
  | .var u =>
    match zdefs u with
    | some (y, K) => if tys y = some (.int M) ∧ M ≠ 256 ∧ M ≤ K then some (.var y) else none
    | none => none
  | .imm .. => none

/-- **The obligation of `trunc (zext y)`.**  The fact the definition of `u` gives at the point (`hu`: `y` holds a value and `u` holds its
    extension; the layer's definition invariant, `DefPoint` of the `zext` statements) and the declared type of `y` give the value of
    `trunc u iM`: `y`'s. -/
theorem hid_truncZext {structs : List (String × List Ty)} {tys : Nat → Option Ty} {zdefs : Nat → Option (Nat × Nat)}
    {e : HEnv} (hfit : FitAt tys structs e) {st st₁ : H.State} {ds : List (Nat × Ty)} {a ra : Operand} {M : Nat}
    {vals : List H.Val} {o : Operand} (hra : H.evalOp e ra = H.evalOp e a)
    (hrec : truncZextOf tys zdefs ra M = some o)
    (hu : ∀ u y K, ra = .var u → zdefs u = some (y, K) → ∃ yv, e[y]? = some yv ∧ e[u]? = zextVal K yv)
    (hst : HStep c I e st ⟨ds, .base (.cast .trunc a (.int M))⟩ (.ok vals st₁)) :
    ∃ w, vals = [w] ∧ H.evalOp e o = some w := by
  cases hst with
  | ok hi =>
    obtain ⟨x, v, hxa, -, hv, hvals, -⟩ := stepInst_cast_ok.mp hi
    unfold truncZextOf at hrec
    split at hrec
    · next u =>
      split at hrec
      · next y K hz =>
        split at hrec
        · next hc =>
          cases hrec
          obtain ⟨yv, hy, hzu⟩ := hu u y K rfl hz
          have hxu : e[u]? = some x := hra.trans hxa
          rw [hxu] at hzu
          obtain ⟨hty, hM, hMK⟩ := hc
          obtain ⟨n, rfl, hn⟩ := fit_int (hfit y _ yv hty hy) hM
          simp only [zextVal] at hzu
          cases hzu
          have hn' : n < 2 ^ K := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hMK)
          have hwrap : wrap K (n : Int) = n := wrap_of_lt hn'
          simp only [H.castVal, hwrap] at hv
          split at hv
          · cases hv
          · simp only [CastOp.eval, H.State.word, H.Val.word, Option.some.injEq] at hv
            subst hv
            simp only [Ty.bits, wrap_of_lt hn] at hvals
            exact ⟨_, hvals, hy⟩
        · cases hrec
      · cases hrec
    · cases hrec
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs

/-! ## The indexed form of the alias layer

The shared alias layer (`AliasGen`) asks, for an entry `v ↦ o` whose defining statement has destinations `ds` and produced `vals`, that
`Obl ds v vals e o` hold: the value at the position `v` has among the destinations is what `o` evaluates to.  For one destination
(every statement of R2 and R3) it is the obligations above at position 0. -/

/-- The obligation of an alias entry over the produced values, indexed by the destination's position. -/
def Obl (ds : List (Nat × Ty)) (v : Nat) (vals : List H.Val) (e : HEnv) (o : Operand) : Prop :=
  ∀ j : Nat, (ds[j]?).map Prod.fst = some v → ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w

theorem obl_single {ds : List (Nat × Ty)} {v : Nat} {ty : Ty} {vals : List H.Val} {e : HEnv} {o : Operand}
    (hd : ds = [(v, ty)]) (h : ∃ w, vals = [w] ∧ H.evalOp e o = some w) : Obl ds v vals e o := by
  subst hd
  unfold Obl
  intro j hj
  obtain ⟨w, rfl, hw⟩ := h
  cases j with
  | zero => exact ⟨w, rfl, hw⟩
  | succ j => simp at hj

theorem hid_constLoad_obl {structs : List (String × List Ty)} {globals : List HGlobal} (hstr : c.structs = structs)
    (hglob : c.globals = globals) {S : List SEntry} {e : HEnv} {st st₁ : H.State} {v x : Nat} {t ty : Ty}
    {vals : List H.Val} {o : Operand} (hinv : SRInv S e) (hrec : foldLoad structs globals S x ty = some o)
    (hst : HStep c I e st ⟨[(v, t)], .constLoad ty (.var x)⟩ (.ok vals st₁)) : Obl [(v, t)] v vals e o :=
  obl_single rfl (hid_constLoad hstr hglob hinv hrec hst)

theorem hid_identity_obl {structs : List (String × List Ty)} {tys : Nat → Option Ty} {e : HEnv}
    (hfit : FitAt tys structs e) {st st₁ : H.State} {v : Nat} {t : Ty} {op : BinOp} {a b ra rb : Operand}
    {vals : List H.Val} {o : Operand} (hra : H.evalOp e ra = H.evalOp e a) (hrb : H.evalOp e rb = H.evalOp e b)
    (hrec : identityBin tys op ra rb = some o) (hst : HStep c I e st ⟨[(v, t)], .base (.bin op a b)⟩ (.ok vals st₁)) :
    Obl [(v, t)] v vals e o :=
  obl_single rfl (hid_identity hfit hra hrb hrec hst)

theorem hid_truncZext_obl {structs : List (String × List Ty)} {tys : Nat → Option Ty} {zdefs : Nat → Option (Nat × Nat)}
    {e : HEnv} (hfit : FitAt tys structs e) {st st₁ : H.State} {v : Nat} {t : Ty} {a ra : Operand} {M : Nat}
    {vals : List H.Val} {o : Operand} (hra : H.evalOp e ra = H.evalOp e a)
    (hrec : truncZextOf tys zdefs ra M = some o)
    (hu : ∀ u y K, ra = .var u → zdefs u = some (y, K) → ∃ yv, e[y]? = some yv ∧ e[u]? = zextVal K yv)
    (hst : HStep c I e st ⟨[(v, t)], .base (.cast .trunc a (.int M))⟩ (.ok vals st₁)) : Obl [(v, t)] v vals e o :=
  obl_single rfl (hid_truncZext hfit hra hrec hu hst)

end sim

end Fe.Sonatina.Stage3.Place.FoldRules
