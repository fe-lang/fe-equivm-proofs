import Fe.Sonatina.Cfg.HInst

/-!
# Interprocedural simulation with per-function conventions (`s3/conv/DESIGN.md`)

The relational development of `Cfg/Sem.lean`, `Cfg/Sim.lean` relates a function to its transformed
self with one relation on arguments and results for every function (`CallLe`, `FuncSimAt`), and
`secRefinesH_of_funcSim` lifts it to sections that share one instruction context.  A pass that
changes signatures and call sites together (`expand_abi`, `obj_byval_abi`) or the struct table
(`obj_lower`, `evm_legalize`, `const_data`) needs a convention per function and two contexts.

- `Rel2 L' L`: `Rel` between the output's language `L'` and the input's `L`, over one syntax.
  `Rel.toRel2` is the single-language case.
- `Conv R`: a function's calling convention over `R`'s worlds.  `pre` relates the arguments and
  states at entry (both states, all arguments); `rv` relates the results at an extended world,
  with the call at hand; `post` and `ref` add the state relation and the excuse.  `Conv.id R` is
  `CallLe`'s relation.
- `CallLeConv K C' C`, `FuncSimConv K g C f' f`, `ExecFunc.of_funcs_conv`: the callee-side
  obligation, the caller-side use, and the call-depth induction of `ExecFunc.of_funcs_at`, over a
  table `K` of conventions.
- `Rel2.Fund`, `ExecBodyO.fund2`, `OneBlock.fund2`, `ExecBlocksO.fund2`, `funcSimConv_refl`,
  `Sim2`: the fundamental lemma and the block simulation for two languages, so that unchanged
  functions and statements are checked once whatever the conventions of their callees are
  (`Conv.Serves`).
- `secRefinesH_of_conv`: `H.SecRefines S S'` for sections with different contexts from a table of
  conventions; `secRefinesH_of_funcSim_conv` derives `secRefinesH_of_funcSim` from it.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

variable {F B S T : Type} {Y : Syn F B S T}

/-! ## Relations between the runs of two languages -/

/-- A Kripke relation between the runs of an output in `L'` and of an input in `L`, over one
    syntax: `Rel` with the two languages apart. -/
structure Rel2 (L' L : Lang Y) where
  W : Type
  le : W → W → Prop
  le_refl : ∀ ρ, le ρ ρ
  le_trans : ∀ {a b c : W}, le a b → le b c → le a c
  val : W → L'.V → L.V → Prop
  st : W → L'.St → L.St → Prop
  halt : L'.H → L.H → Prop
  env : W → L'.Env → L.Env → Prop
  val_mono : ∀ {ρ ρ' : W} {v' : L'.V} {v : L.V}, le ρ ρ' → val ρ v' v → val ρ' v' v

/-- A relation of one language is a relation between two copies of it. -/
def Rel.toRel2 {L : Lang Y} (R : Rel L) : Rel2 L L where
  W := R.W
  le := R.le
  le_refl := R.le_refl
  le_trans := R.le_trans
  val := R.val
  st := R.st
  halt := R.halt
  env := R.env
  val_mono := R.val_mono

namespace Rel2

variable {L' L : Lang Y} (R : Rel2 L' L)

/-- Statements' results, related at an extension of the world: or the output's statement goes on and
    the input's halts in an excuse. -/
def sres (ρ : R.W) : SRes L'.V L'.St L'.H → SRes L.V L.St L.H → Prop
  | .ok vs' st', .ok vs st => ∃ ρ', R.le ρ ρ' ∧ List.Forall₂ (R.val ρ') vs' vs ∧ R.st ρ' st' st
  | .ok _ _, .halt h => L.Excuse h
  | .halt h', .halt h => R.halt h' h
  | _, _ => False

/-- Terminators' results. -/
def tres (ρ : R.W) : TRes L'.V L'.St L'.H → TRes L.V L.St L.H → Prop
  | .goto d' st', .goto d st => d' = d ∧ ∃ ρ', R.le ρ ρ' ∧ R.st ρ' st' st
  | .ret vs' st', .ret vs st => ∃ ρ', R.le ρ ρ' ∧ List.Forall₂ (R.val ρ') vs' vs ∧ R.st ρ' st' st
  | .halt h', .halt h => R.halt h' h
  | _, _ => False

/-- Runs of statements' results. -/
def bres (ρ : R.W) : L'.BO → L.BO → Prop
  | .cont e' st', .cont e st => ∃ ρ', R.le ρ ρ' ∧ R.env ρ' e' e ∧ R.st ρ' st' st
  | .halt h', .halt h => R.halt h' h
  | _, _ => False

/-- Functions' results. -/
def fres (ρ : R.W) : L'.FO → L.FO → Prop
  | .ret vs' st', .ret vs st => ∃ ρ', R.le ρ ρ' ∧ List.Forall₂ (R.val ρ') vs' vs ∧ R.st ρ' st' st
  | .halt h', .halt h => R.halt h' h
  | _, _ => False

/-- The input's result excuses the output's, or they relate. -/
def ref (ρ : R.W) (o' : L'.FO) (o : L.FO) : Prop := (∃ x, o = .halt x ∧ L.Excuse x) ∨ R.fres ρ o' o

/-- The same for runs of statements. -/
def bref (ρ : R.W) (b' : L'.BO) (b : L.BO) : Prop :=
  (∃ x, b = .halt x ∧ L.Excuse x) ∨ R.bres ρ b' b

variable {R}

theorem fres_weaken {ρ ρ' : R.W} {o' : L'.FO} {o : L.FO} (h : R.le ρ ρ') (ho : R.fres ρ' o' o) :
    R.fres ρ o' o := by
  cases o' <;> cases o <;> simp only [fres] at ho ⊢
  · obtain ⟨ρ'', h', hv, hs⟩ := ho
    exact ⟨ρ'', R.le_trans h h', hv, hs⟩
  · exact ho

theorem ref_weaken {ρ ρ' : R.W} {o' : L'.FO} {o : L.FO} (h : R.le ρ ρ') (ho : R.ref ρ' o' o) :
    R.ref ρ o' o := ho.imp id (fres_weaken h)

theorem bref_weaken {ρ ρ' : R.W} {b' : L'.BO} {b : L.BO} (h : R.le ρ ρ') (hb : R.bref ρ' b' b) :
    R.bref ρ b' b := by
  refine hb.imp id fun hb => ?_
  cases b' <;> cases b <;> simp only [bres] at hb ⊢
  · obtain ⟨ρ'', h', he, hs⟩ := hb
    exact ⟨ρ'', R.le_trans h h', he, hs⟩
  · exact hb

/-- The fundamental law: the languages' primitives respect the relation, and its environments are
    monotone in the world and related for the empty ones. -/
structure Fund (R : Rel2 L' L) : Prop where
  env_mono : ∀ {ρ ρ' e' e}, R.le ρ ρ' → R.env ρ e' e → R.env ρ' e' e
  env_empty : ∀ ρ, R.env ρ {} {}
  evalOp : ∀ {ρ e' e o v'}, R.env ρ e' e → L'.evalOp e' o = some v' →
    ∃ v, L.evalOp e o = some v ∧ R.val ρ v' v
  bindV : ∀ {ρ e' e ds vs' vs e₁'}, R.env ρ e' e → List.Forall₂ (R.val ρ) vs' vs →
    L'.bindV e' ds vs' = some e₁' → ∃ e₁, L.bindV e ds vs = some e₁ ∧ R.env ρ e₁' e₁
  stmt : ∀ {ρ e' e st' st s r'}, R.env ρ e' e → R.st ρ st' st → L'.stmt e' st' s r' →
    ∃ r, L.stmt e st s r ∧ R.sres ρ r' r
  term : ∀ {ρ e' e st' st t r'}, R.env ρ e' e → R.st ρ st' st → L'.term e' st' t r' →
    ∃ r, L.term e st t r ∧ R.tres ρ r' r

theorem Fund.mapM (hF : R.Fund) {ρ : R.W} {e' : L'.Env} {e : L.Env} (he : R.env ρ e' e) :
    ∀ {as : List Operand} {vs' : List L'.V}, as.mapM (L'.evalOp e') = some vs' →
      ∃ vs, as.mapM (L.evalOp e) = some vs ∧ List.Forall₂ (R.val ρ) vs' vs
  | [], vs', h => by simp at h; subst h; exact ⟨[], rfl, .nil⟩
  | a :: as, vs', h => by
    rw [List.mapM_cons] at h
    rcases ha : L'.evalOp e' a with _ | v'
    · rw [ha] at h; simp at h
    rcases hl : as.mapM (L'.evalOp e') with _ | ws'
    · rw [ha, hl] at h; simp at h
    rw [ha, hl] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨v, hv, hr⟩ := hF.evalOp he ha
    obtain ⟨ws, hws, hrs⟩ := hF.mapM he hl
    exact ⟨v :: ws, by rw [List.mapM_cons, hv, hws]; rfl, .cons hr hrs⟩

/-- Entering a block respects the relation. -/
theorem Fund.enter (hF : R.Fund) {ρ : R.W} {e' : L'.Env} {e : L.Env} (he : R.env ρ e' e)
    (prev : Option Nat) (b : B) {e₁' : L'.Env} (h : L'.enter e' prev b = some e₁') :
    ∃ e₁, L.enter e prev b = some e₁ ∧ R.env ρ e₁' e₁ := by
  unfold Lang.enter at h ⊢
  rcases hm : (Y.phis b).mapM (fun φ => prev >>= Steps.inc φ >>= L'.evalOp e') with _ | vs'
  · rw [hm] at h; cases h
  rw [hm] at h
  have key : ∀ (ps : List Phi) {vs' : List L'.V},
      ps.mapM (fun φ => prev >>= Steps.inc φ >>= L'.evalOp e') = some vs' →
      ∃ vs, ps.mapM (fun φ => prev >>= Steps.inc φ >>= L.evalOp e) = some vs ∧
        List.Forall₂ (R.val ρ) vs' vs := by
    intro ps
    induction ps with
    | nil => intro vs' h; simp at h; subst h; exact ⟨[], rfl, .nil⟩
    | cons φ ps ih =>
      intro vs' h
      rw [List.mapM_cons] at h
      rcases hφ : prev >>= Steps.inc φ >>= L'.evalOp e' with _ | v'
      · rw [hφ] at h; simp at h
      rcases hl : ps.mapM (fun φ => prev >>= Steps.inc φ >>= L'.evalOp e') with _ | ws'
      · rw [hφ, hl] at h; simp at h
      rw [hφ, hl] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      obtain ⟨ws, hws, hrs⟩ := ih hl
      rcases hp : prev >>= Steps.inc φ with _ | o
      · rw [hp] at hφ; cases hφ
      rw [hp] at hφ
      obtain ⟨v, hv, hr⟩ := hF.evalOp he hφ
      refine ⟨v :: ws, ?_, .cons hr hrs⟩
      rw [List.mapM_cons, hp, hws]
      simp [hv]
  obtain ⟨vs, hvs, hr⟩ := key _ hm
  rw [hvs]
  exact hF.bindV he hr h

end Rel2

theorem Rel.toRel2_sres {L : Lang Y} (R : Rel L) (ρ : R.W) (r' r : SRes L.V L.St L.H) :
    R.toRel2.sres ρ r' r ↔ R.sres ρ r' r := by
  cases r' <;> cases r <;> exact Iff.rfl

theorem Rel.toRel2_tres {L : Lang Y} (R : Rel L) (ρ : R.W) (r' r : TRes L.V L.St L.H) :
    R.toRel2.tres ρ r' r ↔ R.tres ρ r' r := by
  cases r' <;> cases r <;> exact Iff.rfl

theorem Rel.toRel2_fres {L : Lang Y} (R : Rel L) (ρ : R.W) (o' o : L.FO) :
    R.toRel2.fres ρ o' o ↔ R.fres ρ o' o := by
  cases o' <;> cases o <;> exact Iff.rfl

theorem Rel.Fund.toRel2 {L : Lang Y} {R : Rel L} (hF : R.Fund) : R.toRel2.Fund where
  env_mono := hF.env_mono
  env_empty := hF.env_empty
  evalOp := hF.evalOp
  bindV := hF.bindV
  stmt he hs h :=
    let ⟨r, hr, hrel⟩ := hF.stmt he hs h
    ⟨r, hr, (Rel.toRel2_sres R _ _ _).mpr hrel⟩
  term he hs h :=
    let ⟨r, hr, hrel⟩ := hF.term he hs h
    ⟨r, hr, (Rel.toRel2_tres R _ _ _).mpr hrel⟩

theorem Rel.toRel2_ref {L : Lang Y} (R : Rel L) (ρ : R.W) (o' o : L.FO) :
    R.toRel2.ref ρ o' o ↔ R.ref ρ o' o := by
  unfold Rel2.ref Rel.ref
  rw [Rel.toRel2_fres]

/-! ## Conventions -/

/-- A call: the output's arguments and state, the input's. -/
structure Call (L' L : Lang Y) where
  args' : List L'.V
  st' : L'.St
  args : List L.V
  st : L.St

/-- What a call returned: the output's results and state, the input's. -/
structure Ret (L' L : Lang Y) where
  vals' : List L'.V
  st' : L'.St
  vals : List L.V
  st : L.St

/-- A function's calling convention over the worlds of `R`: `pre` is what a call must establish
    and the callee may assume (both states, every argument); `rv` is what the callee establishes
    about its results, at the world it returns at, with the call at hand.  The states at the
    return are related by `R.st` at that world (`Conv.post`). -/
structure Conv {L' L : Lang Y} (R : Rel2 L' L) where
  pre : R.W → Call L' L → Prop
  rv : R.W → R.W → Call L' L → Ret L' L → Prop

namespace Conv

variable {L' L : Lang Y} {R : Rel2 L' L}

/-- How a call may end: returned at an extension of the world, with the states related there and
    the results related by the convention, or halted as `R.halt` relates. -/
def post (k : Conv R) (ρ : R.W) (c : Call L' L) : L'.FO → L.FO → Prop
  | .ret vs' st₁', .ret vs st₁ =>
    ∃ ρ₁, R.le ρ ρ₁ ∧ R.st ρ₁ st₁' st₁ ∧ k.rv ρ ρ₁ c ⟨vs', st₁', vs, st₁⟩
  | .halt x', .halt x => R.halt x' x
  | _, _ => False

/-- `post`, or the input halts with an excuse. -/
def ref (k : Conv R) (ρ : R.W) (c : Call L' L) (o' : L'.FO) (o : L.FO) : Prop :=
  (∃ x, o = .halt x ∧ L.Excuse x) ∨ k.post ρ c o' o

/-- Nothing can call it. -/
def Dead (k : Conv R) : Prop := ∀ ρ c, ¬ k.pre ρ c

/-- A callee proved at `A` serves callers that assume `B`: every call `B` accepts is one `A`
    accepts, and every result `A` gives is one `B` promises. -/
def Serves (A B : Conv R) : Prop :=
  (∀ ρ c, B.pre ρ c → A.pre ρ c) ∧ ∀ ρ c o' o, A.post ρ c o' o → B.post ρ c o' o

theorem Serves.refl (A : Conv R) : A.Serves A := ⟨fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem Serves.ref {A B : Conv R} (h : A.Serves B) {ρ : R.W} {c : Call L' L} {o' : L'.FO}
    {o : L.FO} (hr : A.ref ρ c o' o) : B.ref ρ c o' o :=
  hr.imp id (h.2 ρ c o' o)

/-- The convention of a function whose values the relation relates as they are: `CallLe`'s. -/
def id (R : Rel2 L' L) : Conv R where
  pre ρ c := List.Forall₂ (R.val ρ) c.args' c.args ∧ R.st ρ c.st' c.st
  rv _ ρ₁ _ r := List.Forall₂ (R.val ρ₁) r.vals' r.vals

theorem id_post (R : Rel2 L' L) (ρ : R.W) (c : Call L' L) (o' : L'.FO) (o : L.FO) :
    (Conv.id R).post ρ c o' o ↔ R.fres ρ o' o := by
  cases o' with
  | ret vs' st' =>
    cases o with
    | ret vs st =>
      constructor
      · rintro ⟨ρ₁, hle, hs, hv⟩
        exact ⟨ρ₁, hle, hv, hs⟩
      · rintro ⟨ρ₁, hle, hv, hs⟩
        exact ⟨ρ₁, hle, hs, hv⟩
    | halt x => exact Iff.rfl
  | halt x' =>
    cases o with
    | ret vs st => exact Iff.rfl
    | halt x => exact Iff.rfl

theorem id_ref (R : Rel2 L' L) (ρ : R.W) (c : Call L' L) (o' : L'.FO) (o : L.FO) :
    (Conv.id R).ref ρ c o' o ↔ R.ref ρ o' o := by
  unfold Conv.ref Rel2.ref
  rw [id_post]

end Conv

/-! ## Calls, callees, and the induction -/

section depth

variable {L' L : Lang Y} {R : Rel2 L' L}

/-- The output's calls `C'` are answered by the input's `C`, call by call, as the table `K` says:
    a call that establishes `pre` is answered with `ref`.  With `K := fun _ => Conv.id R`, it is
    `CallLe`. -/
def CallLeConv (K : String → Conv R) (C' : CallRel L') (C : CallRel L) : Prop :=
  ∀ g ρ (c : Call L' L) o', (K g).pre ρ c → C' g c.args' c.st' o' →
    ∃ o, C g c.args c.st o ∧ (K g).ref ρ c o' o

/-- The per-function refinement of `f` (the input's, its calls answered by `C`) by `f'` (the
    output's, its calls answered by any `C'` below `C` as the table says), at the convention of
    `g`.  With `K := fun _ => Conv.id R`, it is `FuncSimAt`. -/
def FuncSimConv (K : String → Conv R) (g : String) (C : CallRel L) (f' f : F) : Prop :=
  ∀ C', CallLeConv K C' C → ∀ ρ (c : Call L' L) o', (K g).pre ρ c →
    ExecFuncO L' C' f' c.args' c.st' o' → ∃ o, ExecFuncO L C f c.args c.st o ∧ (K g).ref ρ c o' o

/-- Composition by call depth: when each function of `P'` that anyone can call is a `FuncSimConv`
    of the function of its name in `P`, at the convention of that name, the two modules answer
    calls as the table says.  A function of `P'` whose convention no call establishes (`Dead`) has
    no counterpart to prove. -/
theorem ExecFunc.of_funcs_conv {K : String → Conv R} {P P' : String → Option F}
    (hP : ∀ g f', P' g = some f' →
      (K g).Dead ∨ ∃ f, P g = some f ∧ FuncSimConv K g (ExecFunc L P) f' f) :
    CallLeConv K (ExecFunc L' P') (ExecFunc L P) := by
  have key : ∀ n, CallLeConv K (Depth L' P' n) (ExecFunc L P) := by
    intro n
    induction n with
    | zero => intro g ρ c o' _ h; exact h.elim
    | succ n ih =>
      intro g ρ c o' hpre ⟨f', hf', hx⟩
      rcases hP g f' hf' with hd | ⟨f, hf, hsim⟩
      · exact (hd ρ c hpre).elim
      · obtain ⟨o, ho, hr⟩ := hsim _ ih ρ c o' hpre hx
        exact ⟨o, ho.inline hf, hr⟩
  intro g ρ c o' hpre h
  obtain ⟨n, hd⟩ := h.depth
  exact key n g ρ c o' hpre hd

/-- `CallLe` restricted to the callee names `G`. -/
def CallLe2 (R : Rel2 L' L) (G : String → Prop) (C' : CallRel L') (C : CallRel L) : Prop :=
  ∀ ρ g vs' vs st' st o', G g → List.Forall₂ (R.val ρ) vs' vs → R.st ρ st' st →
    C' g vs' st' o' → ∃ o, C g vs st o ∧ R.ref ρ o' o

/-- The calls of a table answer the identity-related calls of every callee whose convention serves
    the identity convention. -/
theorem CallLeConv.callLe2 {K : String → Conv R} {C' : CallRel L'} {C : CallRel L}
    {G : String → Prop} (hC : CallLeConv K C' C)
    (hK : ∀ g, G g → (K g).Serves (Conv.id R)) : CallLe2 R G C' C := by
  intro ρ g vs' vs st' st o' hg hv hs hc
  obtain ⟨o, ho, hr⟩ := hC g ρ ⟨vs', st', vs, st⟩ o' ((hK g hg).1 ρ _ ⟨hv, hs⟩) hc
  exact ⟨o, ho, hr.imp id fun h => (Conv.id_post R _ _ _ _).mp ((hK g hg).2 ρ _ o' o h)⟩

/-- With the identity convention everywhere, `CallLeConv` is `CallLe`. -/
theorem callLe_iff {L : Lang Y} (R : Rel L) (C' C : CallRel L) :
    CallLeConv (fun _ => Conv.id R.toRel2) C' C ↔ CallLe R C' C := by
  constructor
  · intro h ρ g vs' vs st' st o' hv hs hc
    obtain ⟨o, ho, hr⟩ := h g ρ ⟨vs', st', vs, st⟩ o' ⟨hv, hs⟩ hc
    exact ⟨o, ho, (Rel.toRel2_ref R _ _ _).mp ((Conv.id_ref R.toRel2 _ _ _ _).mp hr)⟩
  · intro h g ρ c o' hpre hc
    obtain ⟨o, ho, hr⟩ := h ρ g c.args' c.args c.st' c.st o' hpre.1 hpre.2 hc
    exact ⟨o, ho, (Conv.id_ref R.toRel2 _ _ _ _).mpr ((Rel.toRel2_ref R _ _ _).mpr hr)⟩

/-- With the identity convention everywhere, `FuncSimConv` is `FuncSimAt`. -/
theorem funcSimAt_iff {L : Lang Y} (R : Rel L) (g : String) (C : CallRel L) (f' f : F) :
    FuncSimConv (fun _ => Conv.id R.toRel2) g C f' f ↔ FuncSimAt L R C f' f := by
  constructor
  · intro h C' hC ρ args' args st' st o' hv hs hx
    obtain ⟨o, ho, hr⟩ := h C' ((callLe_iff R C' C).mpr hC) ρ ⟨args', st', args, st⟩ o' ⟨hv, hs⟩ hx
    exact ⟨o, ho, (Rel.toRel2_ref R _ _ _).mp ((Conv.id_ref R.toRel2 _ _ _ _).mp hr)⟩
  · intro h C' hC ρ c o' hpre hx
    obtain ⟨o, ho, hr⟩ := h C' ((callLe_iff R C' C).mp hC) ρ c.args' c.args c.st' c.st o'
      hpre.1 hpre.2 hx
    exact ⟨o, ho, (Conv.id_ref R.toRel2 _ _ _ _).mpr ((Rel.toRel2_ref R _ _ _).mpr hr)⟩

end depth

/-! ## The block simulation and the fundamental lemma, for two languages -/

/-- `Q` is a simulation of `f` (the input's, calls by `C`) by `f'` (the output's, calls by `C'`),
    results related by `E`: `Sim` for two languages. -/
def Sim2 (L' L : Lang Y) (C' : CallRel L') (C : CallRel L) (f' f : F)
    (Q : L'.BState → L.BState → Prop) (E : L'.FO → L.FO → Prop) : Prop :=
  ∀ s' s n', Q s' s → OneBlock L' C' f' s' n' →
    (∃ x, L.Excuse x ∧ ExecBlocksO L C f s (.halt x)) ∨
      match n' with
      | .next t' => ∃ t, Q t' t ∧ ∀ o, ExecBlocksO L C f t o → ExecBlocksO L C f s o
      | .done o' => ∃ o, ExecBlocksO L C f s o ∧ E o' o

theorem Sim2.run {L' L : Lang Y} {C' : CallRel L'} {C : CallRel L} {f' f : F}
    {Q : L'.BState → L.BState → Prop} {E : L'.FO → L.FO → Prop} (h : Sim2 L' L C' C f' f Q E)
    {s' : L'.BState} {o' : L'.FO} (hx : ExecBlocksO L' C' f' s' o') :
    ∀ s, Q s' s → ∃ o, ExecBlocksO L C f s o ∧ ((∃ x, o = .halt x ∧ L.Excuse x) ∨ E o' o) := by
  induction hx with
  | next h₁ _ ih =>
    intro s hQ
    rcases h _ s _ hQ h₁ with ⟨x, hx, hs⟩ | ⟨t, hQt, hfol⟩
    · exact ⟨_, hs, .inl ⟨x, rfl, hx⟩⟩
    · obtain ⟨o, ho, e⟩ := ih t hQt
      exact ⟨o, hfol o ho, e⟩
  | done h₁ =>
    intro s hQ
    rcases h _ s _ hQ h₁ with ⟨x, hx, hs⟩ | ⟨o, ho, e⟩
    · exact ⟨_, hs, .inl ⟨x, rfl, hx⟩⟩
    · exact ⟨o, ho, .inr e⟩

section fund

variable {L' L : Lang Y} {R : Rel2 L' L} {C' : CallRel L'} {C : CallRel L}

/-- Block states related at a world: the same block, entered from the same block. -/
def Rel2.cfg (R : Rel2 L' L) (ρ : R.W) (s' : L'.BState) (s : L.BState) : Prop :=
  s'.2.1 = s.2.1 ∧ s'.2.2.1 = s.2.2.1 ∧ R.env ρ s'.1 s.1 ∧ R.st ρ s'.2.2.2 s.2.2.2

/-- Where one block of each goes, related. -/
def Rel2.next (R : Rel2 L' L) (ρ : R.W) : Next L' → Next L → Prop
  | .next t', .next t => ∃ ρ', R.le ρ ρ' ∧ R.cfg ρ' t' t
  | .done o', .done o => R.fres ρ o' o
  | _, _ => False

/-- Every call of every block of `f` is to a callee of `G`. -/
def CallsIn (Y : Syn F B S T) (G : String → Prop) (f : F) : Prop :=
  ∀ b ∈ Y.blocks f, ∀ s ∈ Y.body b, ∀ g as, Y.call? s = some (g, as) → G g

theorem ExecBodyO.fund2 {G : String → Prop} (hF : R.Fund) (hC : CallLe2 R G C' C)
    {e' : L'.Env} {body : List S} {st' : L'.St} {b' : L'.BO}
    (h : ExecBodyO L' C' e' body st' b') :
    (∀ s ∈ body, ∀ g as, Y.call? s = some (g, as) → G g) →
    ∀ ρ e st, R.env ρ e' e → R.st ρ st' st →
      ∃ b, ExecBodyO L C e body st b ∧ R.bref ρ b' b := by
  induction h with
  | nil => intro _ ρ e st he hs; exact ⟨_, .nil, .inr ⟨ρ, R.le_refl ρ, he, hs⟩⟩
  | step h hb _ ih =>
    intro hG ρ e st he hs
    obtain ⟨r, hr, hrel⟩ := hF.stmt he hs h
    cases r with
    | halt x => exact ⟨_, .halt hr, .inl ⟨x, rfl, hrel⟩⟩
    | ok vs st₁ =>
      obtain ⟨ρ', hle, hvs, hst⟩ := hrel
      obtain ⟨e₁, he₁, hrel₁⟩ := hF.bindV (hF.env_mono hle he) hvs hb
      obtain ⟨b, hrest, hbr⟩ := ih (fun s hs => hG s (List.mem_cons_of_mem _ hs)) ρ' e₁ st₁
        hrel₁ hst
      exact ⟨b, .step hr he₁ hrest, Rel2.bref_weaken hle hbr⟩
  | halt h =>
    intro hG ρ e st he hs
    obtain ⟨r, hr, hrel⟩ := hF.stmt he hs h
    cases r with
    | ok vs st₁ => simp [Rel2.sres] at hrel
    | halt x => exact ⟨_, .halt hr, .inr hrel⟩
  | call hs ha hc hb _ ih =>
    intro hG ρ e st he hst
    obtain ⟨vs, hvs, hrv⟩ := hF.mapM he ha
    obtain ⟨o, ho, hor⟩ := hC ρ _ _ _ _ _ _ (hG _ (List.mem_cons_self ..) _ _ hs) hrv hst hc
    rcases hor with ⟨x, rfl, hx⟩ | hor
    · exact ⟨_, .callHalt hs hvs ho, .inl ⟨x, rfl, hx⟩⟩
    · cases o with
      | halt x => simp [Rel2.fres] at hor
      | ret rs st₁ =>
        obtain ⟨ρ', hle, hrs, hst₁⟩ := hor
        obtain ⟨e₁, he₁, hrel₁⟩ := hF.bindV (hF.env_mono hle he) hrs hb
        obtain ⟨b, hrest, hbr⟩ := ih (fun s hs => hG s (List.mem_cons_of_mem _ hs)) ρ' e₁ st₁
          hrel₁ hst₁
        exact ⟨b, .call hs hvs ho he₁ hrest, Rel2.bref_weaken hle hbr⟩
  | callHalt hs ha hc =>
    intro hG ρ e st he hst
    obtain ⟨vs, hvs, hrv⟩ := hF.mapM he ha
    obtain ⟨o, ho, hor⟩ := hC ρ _ _ _ _ _ _ (hG _ (List.mem_cons_self ..) _ _ hs) hrv hst hc
    rcases hor with ⟨x, rfl, hx⟩ | hor
    · exact ⟨_, .callHalt hs hvs ho, .inl ⟨x, rfl, hx⟩⟩
    · cases o with
      | ret rs st₁ => simp [Rel2.fres] at hor
      | halt x => exact ⟨_, .callHalt hs hvs ho, .inr hor⟩

theorem OneBlock.fund2 {G : String → Prop} (hF : R.Fund) (hC : CallLe2 R G C' C) {f : F}
    {s' : L'.BState} {n' : Next L'} (h : OneBlock L' C' f s' n') (hG : CallsIn Y G f)
    (ρ : R.W) (s : L.BState) (hs : R.cfg ρ s' s) :
    (∃ x, L.Excuse x ∧ OneBlock L C f s (.done (.halt x))) ∨
      ∃ n, OneBlock L C f s n ∧ R.next ρ n' n := by
  obtain ⟨e, p, i, st⟩ := s
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨rfl, rfl, hen, hst⟩ := hs
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter hen _ _ he
    obtain ⟨b, hb₀, hbr⟩ := hbody.fund2 hF hC (hG _ (List.mem_of_find?_eq_some hb)) ρ e₁ st hr₁
      hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .bodyHalt hb he₁ hb₀⟩
    cases b with
    | halt x => simp [Rel2.bres] at hbr
    | cont e₂ st₂ =>
      obtain ⟨ρ', hle, he₂, hst₂⟩ := hbr
      obtain ⟨r, hr, hrr⟩ := hF.term he₂ hst₂ ht
      cases r with
      | goto d st₃ =>
        obtain ⟨rfl, ρ'', hle', hst₃⟩ := hrr
        exact .inr ⟨_, .goto hb he₁ hb₀ hr, ρ'', R.le_trans hle hle', rfl, rfl,
          hF.env_mono hle' he₂, hst₃⟩
      | ret vs st₃ => simp [Rel2.tres] at hrr
      | halt x => simp [Rel2.tres] at hrr
  | ret hb he hbody ht =>
    obtain ⟨rfl, rfl, hen, hst⟩ := hs
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter hen _ _ he
    obtain ⟨b, hb₀, hbr⟩ := hbody.fund2 hF hC (hG _ (List.mem_of_find?_eq_some hb)) ρ e₁ st hr₁
      hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .bodyHalt hb he₁ hb₀⟩
    cases b with
    | halt x => simp [Rel2.bres] at hbr
    | cont e₂ st₂ =>
      obtain ⟨ρ', hle, he₂, hst₂⟩ := hbr
      obtain ⟨r, hr, hrr⟩ := hF.term he₂ hst₂ ht
      cases r with
      | ret vs st₃ =>
        obtain ⟨ρ'', hle', hvs, hst₃⟩ := hrr
        exact .inr ⟨_, .ret hb he₁ hb₀ hr, ρ'', R.le_trans hle hle', hvs, hst₃⟩
      | goto d st₃ => simp [Rel2.tres] at hrr
      | halt x => simp [Rel2.tres] at hrr
  | halt hb he hbody ht =>
    obtain ⟨rfl, rfl, hen, hst⟩ := hs
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter hen _ _ he
    obtain ⟨b, hb₀, hbr⟩ := hbody.fund2 hF hC (hG _ (List.mem_of_find?_eq_some hb)) ρ e₁ st hr₁
      hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .bodyHalt hb he₁ hb₀⟩
    cases b with
    | halt x => simp [Rel2.bres] at hbr
    | cont e₂ st₂ =>
      obtain ⟨ρ', hle, he₂, hst₂⟩ := hbr
      obtain ⟨r, hr, hrr⟩ := hF.term he₂ hst₂ ht
      cases r with
      | halt x => exact .inr ⟨_, .halt hb he₁ hb₀ hr, hrr⟩
      | goto d st₃ => simp [Rel2.tres] at hrr
      | ret vs st₃ => simp [Rel2.tres] at hrr
  | bodyHalt hb he hbody =>
    obtain ⟨rfl, rfl, hen, hst⟩ := hs
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter hen _ _ he
    obtain ⟨b, hb₀, hbr⟩ := hbody.fund2 hF hC (hG _ (List.mem_of_find?_eq_some hb)) ρ e₁ st hr₁
      hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .bodyHalt hb he₁ hb₀⟩
    cases b with
    | cont e₂ st₂ => simp [Rel2.bres] at hbr
    | halt x => exact .inr ⟨_, .bodyHalt hb he₁ hb₀, hbr⟩

theorem ExecBlocksO.fund2 {G : String → Prop} (hF : R.Fund) (hC : CallLe2 R G C' C) {f : F}
    {s' : L'.BState} {o' : L'.FO} (h : ExecBlocksO L' C' f s' o') (hG : CallsIn Y G f)
    (ρ : R.W) (s : L.BState) (hs : R.cfg ρ s' s) :
    ∃ o, ExecBlocksO L C f s o ∧ R.ref ρ o' o := by
  have sim : Sim2 L' L C' C f f (fun s' s => ∃ ρ', R.le ρ ρ' ∧ R.cfg ρ' s' s) (R.fres ρ) := by
    intro s' s n' ⟨ρ', hle, hs⟩ h₁
    rcases h₁.fund2 hF hC hG ρ' s hs with ⟨x, hx, h₂⟩ | ⟨n, h₂, hn⟩
    · exact .inl ⟨x, hx, .done h₂⟩
    · right
      cases n' <;> cases n <;> simp only [Rel2.next] at hn
      · obtain ⟨ρ'', hle', ht⟩ := hn
        exact ⟨_, ⟨ρ'', R.le_trans hle hle', ht⟩, fun o ho => .next h₂ ho⟩
      · exact ⟨_, .done h₂, Rel2.fres_weaken hle hn⟩
  obtain ⟨o, ho, e⟩ := sim.run h s ⟨ρ, R.le_refl ρ, hs⟩
  exact ⟨o, ho, e⟩

/-- The fundamental lemma at conventions: a function that is the same in both languages, whose
    callees' conventions serve the identity convention, and whose own convention is the identity
    convention's equivalent (`Serves` both ways), is a `FuncSimConv`. -/
theorem funcSimConv_refl {G : String → Prop} (hF : R.Fund) {K : String → Conv R} {g : String}
    {C : CallRel L} {f : F} (hg : (Conv.id R).Serves (K g))
    (hK : ∀ g', G g' → (K g').Serves (Conv.id R)) (hG : CallsIn Y G f) :
    FuncSimConv K g C f f := by
  intro C' hC ρ c o' hpre ⟨e, env', he, hp, hr⟩
  obtain ⟨hargs, hst⟩ := hg.1 ρ c hpre
  obtain ⟨env, hp₀, henv⟩ := hF.bindV (hF.env_empty ρ) hargs hp
  obtain ⟨o, ho, hor⟩ := hr.fund2 hF (hC.callLe2 hK) hG ρ (env, none, Y.bid e, c.st)
    ⟨rfl, rfl, henv, hst⟩
  exact ⟨o, ⟨e, env, he, hp₀, ho⟩, hor.imp id fun h => hg.2 ρ c o' o ((Conv.id_post R _ _ _ _).mpr h)⟩

end fund

/-- `ExecBlocksO.fund` (`Cfg/Sim.lean`) from `ExecBlocksO.fund2`: the single-language fundamental
    lemma is the diagonal case, with every callee name allowed.  (`Sim.lean` is not edited; its
    proofs could be replaced by this one.) -/
theorem ExecBlocksO.fund_of_fund2 {L : Lang Y} {R : Rel L} {C' C : CallRel L} (hF : R.Fund)
    (hC : CallLe R C' C) {f : F} {s' : L.BState} {o' : L.FO} (h : ExecBlocksO L C' f s' o')
    (ρ : R.W) (s : L.BState) (hs : R.cfg ρ s' s) :
    ∃ o, ExecBlocksO L C f s o ∧ R.ref ρ o' o := by
  have hC2 : CallLe2 R.toRel2 (fun _ => True) C' C := fun ρ g vs' vs st' st o' _ hv hs hc => by
    obtain ⟨o, ho, hr⟩ := hC ρ g vs' vs st' st o' hv hs hc
    exact ⟨o, ho, (Rel.toRel2_ref R _ _ _).mpr hr⟩
  obtain ⟨o, ho, hr⟩ := h.fund2 (R := R.toRel2) (G := fun _ => True) hF.toRel2 hC2
    (fun _ _ _ _ _ _ _ => trivial) ρ s hs
  exact ⟨o, ho, (Rel.toRel2_ref R _ _ _).mp hr⟩

/-! ## Sections of H with two contexts -/

/-- The entry of a step whose sections have their own contexts, at one execution environment `I` and one world `w`: a halting
    run of the output's entry from `State.init w` is matched by one of the input's whose outcome refines it, when each function
    of the output is a `FuncSimConv` of the input's function of its name under the conventions `K` (or `Dead`), the entry
    convention's `pre` holds at `ρ₀` of the two initial states, and a related halting outcome refines (`hres`).
    `secRefinesH_of_conv` and `secRefinesIfH_of_conv` are this at every `I` and `w`; `secRefinesQH_of_funcSimVO` at the worlds
    that have the code owner's account. -/
theorem secRefinesH_at_of_conv {S S' : H.HSection} {c' c : H.Ctx} (hc' : S'.ctx = c') (hc : S.ctx = c)
    {I : ExecutionEnv} {R : Rel2 (HLang c' I) (HLang c I)} (K : String → Conv R) {w : World} (ρ₀ : R.W)
    (hρ₀ : (K S.entry).pre ρ₀ ⟨[], H.State.init w, [], H.State.init w⟩)
    (hres : ∀ out out₀ : H.Outcome, R.halt out out₀ → H.OutRefines out₀ out) (hentry : S'.entry = S.entry)
    (hf : ∀ g f', S'.module.func? g = some f' → (K g).Dead ∨
      ∃ f, S.module.func? g = some f ∧ FuncSimConv K g (ExecFunc (HLang c I) S.module.func?) f' f)
    {out : H.Outcome} (h : H.ExecFunc S' I S'.entry [] (H.State.init w) (.halt out)) :
    ∃ out₀, H.ExecFunc S I S.entry [] (H.State.init w) (.halt out₀) ∧ H.OutRefines out₀ out := by
  subst hc' hc
  have h' := execFunc_gen h
  rw [hentry] at h'
  obtain ⟨o₀, h₀, hr⟩ := ExecFunc.of_funcs_conv hf S.entry ρ₀ ⟨[], H.State.init w, [], H.State.init w⟩ (.halt out)
    hρ₀ h'
  rcases hr with ⟨x, rfl, rfl | rfl⟩ | hr
  · exact ⟨.ub, gen_execFunc h₀, .inl rfl⟩
  · exact ⟨.exhausted, gen_execFunc h₀, .inr (.inl rfl)⟩
  · cases o₀ with
    | ret _ _ => exact hr.elim
    | halt out₀ => exact ⟨out₀, gen_execFunc h₀, hres out out₀ hr⟩

/-- A step whose sections have their own contexts (`c'` for the output `S'`, `c` for the input `S`),
    each of whose functions is a `FuncSimConv` of the input's function of its name under a table of
    conventions `K I` (in every execution environment), refines at the entry (`SecRefines`).  The
    entry takes no arguments and starts at `State.init w` on both sides: `hρ₀` is the entry
    convention's `pre` there (the identity convention at a world that relates the two initial
    states), and a related halting outcome refines (`hres`).  A function of the output that no
    call can reach through its convention (`Dead`) has no counterpart to prove. -/
theorem secRefinesH_of_conv {S S' : H.HSection} {c' c : H.Ctx} (hc' : S'.ctx = c')
    (hc : S.ctx = c) {R : ∀ I, Rel2 (HLang c' I) (HLang c I)} (K : ∀ I, String → Conv (R I))
    (ρ₀ : ∀ I (_ : World), (R I).W)
    (hρ₀ : ∀ I (w : World), (K I S.entry).pre (ρ₀ I w)
      ⟨[], H.State.init w, [], H.State.init w⟩)
    (hres : ∀ I (out out₀ : H.Outcome), (R I).halt out out₀ → H.OutRefines out₀ out)
    (hentry : S'.entry = S.entry)
    (hf : ∀ g f', S'.module.func? g = some f' → (∀ I, (K I g).Dead) ∨
      ∃ f, S.module.func? g = some f ∧
        ∀ I, FuncSimConv (K I) g (ExecFunc (HLang c I) S.module.func?) f' f) :
    H.SecRefines S S' := fun I w _ h =>
  secRefinesH_at_of_conv hc' hc (K I) (ρ₀ I w) (hρ₀ I w) (hres I) hentry
    (fun g f' hg => (hf g f' hg).imp (· I) fun ⟨f, hfS, hsim⟩ => ⟨f, hfS, hsim I⟩) h

/-- Equal values, states, environments and outcomes between the output in `c'` and the input in
    `c`, one world: the relation of a pass that touches no memory and keeps its values (an
    aggregate ABI change relates them through the conventions). -/
def Rel2.eqH (c' c : H.Ctx) (I : ExecutionEnv) : Rel2 (HLang c' I) (HLang c I) where
  W := Unit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  val _ := Eq
  st _ := Eq
  halt := Eq
  env _ := Eq
  val_mono _ h := h

theorem Rel2.eqH_self (c : H.Ctx) (I : ExecutionEnv) :
    Rel2.eqH c c I = (Rel.eq (HLang c I)).toRel2 := rfl

/-- The fundamental law of `Rel2.eqH` in one context. -/
theorem fundEqH (c : H.Ctx) (I : ExecutionEnv) : (Rel2.eqH c c I).Fund :=
  (Rel.eq_fund (HLang c I)).toRel2

/-! ## Statements that do not read the context

A pass that changes the struct table or the symbols leaves most statements alone.  The ones that
read the context are `gep` (struct offsets), `agg.make`, aggregate `mload`/`mstore`, `alloca` of an
aggregate (sizes), `sym_addr`/`sym_size` and the object instructions that read sizes or offsets
(`obj.alloc`, `obj.proj`, `obj.index`, `obj.load`, `obj.store`) and the constant references (`const.ref`
and `const.load` read the globals, `const.proj` and `const.load` the struct table; `const.index` reads
neither, but is kept with the others); every other statement runs the same in any context. -/

/-- The statement does not read the context's struct table or symbols. -/
def _root_.Fe.Sonatina.H.HInst.ctxFree : H.HInst → Bool
  | .base (.mload _ ty) | .base (.mstore _ _ ty) | .base (.alloca ty) => H.Ty.value ty
  | .base (.symAddr _) | .base (.symSize _) => false
  | .base _ => true
  | .gep _ _ _ | .aggMake _ _ | .enumMake _ _ _ | .enumGetTag _ _ | .enumAssertVariantRef _ _ _
  | .enumProj _ _ _ _ => false
  | .objAlloc _ | .objProj .. | .objIndex .. | .objLoad .. | .objStore .. | .objStoreV .. => false
  | .constRef .. | .constProj .. | .constIndex .. | .constLoad .. => false
  | _ => true

theorem stepInst_ctxFree {c' c : H.Ctx} (I : ExecutionEnv) (env : H.HEnv) (st : H.State)
    {i : H.HInst} (h : i.ctxFree = true) : H.stepInst c' I env st i = H.stepInst c I env st i := by
  cases i with
  | base i =>
    cases i
    case mload a ty => simp only [H.HInst.ctxFree] at h; simp [H.stepInst, h]
    case mstore a v ty => simp only [H.HInst.ctxFree] at h; simp [H.stepInst, h]
    case symAddr s => cases h
    case symSize s => cases h
    all_goals rfl
  | gep _ _ _ => cases h
  | aggMake _ _ => cases h
  | enumMake _ _ _ => cases h
  | enumGetTag _ _ => cases h
  | enumAssertVariantRef _ _ _ => cases h
  | enumProj _ _ _ _ => cases h
  | enumTag _ => rfl
  | enumIsVariant _ _ => rfl
  | enumAssertVariant _ _ => rfl
  | enumExtract _ _ _ => rfl
  | mloadBytes _ _ => rfl
  | truncNuw _ _ => rfl
  | extractConst _ _ => rfl
  | divOvf _ _ _ => rfl
  | bswap _ => rfl
  | objMaterializeStack _ _ => rfl
  | objAlloc _ => cases h
  | objProj _ _ _ => cases h
  | objIndex _ _ _ => cases h
  | objLoad _ _ => cases h
  | objStore _ _ _ => cases h
  | objStoreV _ _ _ => cases h
  | constRef _ _ => cases h
  | constProj _ _ _ => cases h
  | constIndex _ _ _ => cases h
  | constLoad _ _ => cases h

theorem sizeOf_value {structs : List (String × List Ty)} {ty : Ty} (h : H.Ty.value ty = true)
    (fuel : Nat) : H.sizeOf structs fuel ty = some 32 := by
  cases ty <;> simp_all [H.Ty.value, H.sizeOf]

/-- A statement that does not read the context steps in `c'` as in `c`. -/
theorem hstep_ctxFree {c' c : H.Ctx} {I : ExecutionEnv} {env : H.HEnv} {st : H.State}
    {s : H.HStmt} {r : SRes H.Val H.State H.Outcome} (h : s.inst.ctxFree = true)
    (hs : HStep c' I env st s r) : HStep c I env st s r := by
  cases hs with
  | ok hi => exact .ok ((stepInst_ctxFree I env st h).symm.trans hi)
  | exit hi => exact .exit ((stepInst_ctxFree I env st h).symm.trans hi)
  | ub hi => exact .ub ((stepInst_ctxFree I env st h).symm.trans hi)
  | alloca hs hn ha hf =>
    rw [hs] at h
    exact .alloca hs (by rw [sizeOf_value h] at hn ⊢; exact hn) ha hf
  | objAlloc hs _ _ _ => rw [hs] at h; cases h
  | malloc hs hv hsc hbud ha hf => exact .malloc hs hv hsc hbud ha hf
  | exhausted hs hv hsc hbud => exact .exhausted hs hv hsc hbud

/-- `secRefinesH_of_funcSim` from `secRefinesH_of_conv`: one relation, the identity convention for
    every function, and the same context. -/
theorem secRefinesH_of_funcSim_conv {S S' : H.HSection} {R : ∀ I, Rel (HLang S.ctx I)}
    (ρ₀ : ∀ I (_ : World), (R I).W)
    (hρ₀ : ∀ I (w : World), (R I).st (ρ₀ I w) (H.State.init w) (H.State.init w))
    (hres : ∀ I (out out₀ : H.Outcome), (R I).halt out out₀ → H.OutRefines out₀ out)
    (hentry : S'.entry = S.entry)
    (hsym : S'.symbols = S.symbols) (hstr : S'.module.structs = S.module.structs)
    (hglob : S'.module.globals = S.module.globals)
    (hf : ∀ g f', S'.module.func? g = some f' → ∃ f, S.module.func? g = some f ∧
      ∀ I, FuncSimAt (HLang S.ctx I) (R I) (ExecFunc (HLang S.ctx I) S.module.func?) f' f) :
    H.SecRefines S S' := by
  have hctx : S'.ctx = S.ctx := by simp only [H.HSection.ctx, hsym, hstr, hglob]
  refine secRefinesH_of_conv (R := fun I => (R I).toRel2)
    (K := fun I _ => Conv.id (R I).toRel2) hctx rfl ρ₀ (fun I w => ⟨.nil, hρ₀ I w⟩) hres hentry
    fun g f' hg => ?_
  obtain ⟨f, hfS, hsim⟩ := hf g f' hg
  exact .inr ⟨f, hfS, fun I => (funcSimAt_iff (R I) g _ f' f).mpr (hsim I)⟩


/-! ## Refinement under a condition on the execution environment

`secRefinesIfH_of_conv` is `secRefinesH_of_conv` with the condition `Q I` on the environment of the call (`H.SecRefinesIf Q`) threaded through
the relation and the conventions (`R I hQ`, `K I hQ`): a pass that reads the code (`const_data` reads the bytes of the blobs the code embeds)
holds only for the code the call runs (`Q I := P I.code`), and a pass that uses a bound on the calldata holds only where it is `CalldataFits`.
The statement is that of `secRefinesH_of_conv`, with `hQ` in each quantifier over the environment `I`; both are
`secRefinesH_at_of_conv` at each `I` and world.
`secRefinesIfH_of_funcSim_conv` is `secRefinesH_of_funcSim_conv` likewise. -/

/-- `secRefinesH_of_conv` under a condition `Q` on the execution environment of the call. -/
theorem secRefinesIfH_of_conv {Q : ExecutionEnv → Prop} {S S' : H.HSection} {c' c : H.Ctx} (hc' : S'.ctx = c')
    (hc : S.ctx = c) {R : ∀ I, Q I → Rel2 (HLang c' I) (HLang c I)}
    (K : ∀ I (hQ : Q I), String → Conv (R I hQ))
    (ρ₀ : ∀ I (hQ : Q I) (_ : World), (R I hQ).W)
    (hρ₀ : ∀ I (hQ : Q I) (w : World), (K I hQ S.entry).pre (ρ₀ I hQ w)
      ⟨[], H.State.init w, [], H.State.init w⟩)
    (hres : ∀ I (hQ : Q I) (out out₀ : H.Outcome), (R I hQ).halt out out₀ → H.OutRefines out₀ out)
    (hentry : S'.entry = S.entry)
    (hf : ∀ g f', S'.module.func? g = some f' → (∀ I hQ, (K I hQ g).Dead) ∨
      ∃ f, S.module.func? g = some f ∧
        ∀ I hQ, FuncSimConv (K I hQ) g (ExecFunc (HLang c I) S.module.func?) f' f) :
    H.SecRefinesIf Q S S' := fun I w _ hQ h =>
  secRefinesH_at_of_conv hc' hc (K I hQ) (ρ₀ I hQ w) (hρ₀ I hQ w) (hres I hQ) hentry
    (fun g f' hg => (hf g f' hg).imp (· I hQ) fun ⟨f, hfS, hsim⟩ => ⟨f, hfS, hsim I hQ⟩) h

/-- `secRefinesH_of_funcSim_conv` under a condition on the execution environment: one relation, the identity convention for every
    function, and the same context. -/
theorem secRefinesIfH_of_funcSim_conv {Q : ExecutionEnv → Prop} {S S' : H.HSection}
    {R : ∀ I, Q I → Rel (HLang S.ctx I)} (ρ₀ : ∀ I (hQ : Q I) (_ : World), (R I hQ).W)
    (hρ₀ : ∀ I (hQ : Q I) (w : World), (R I hQ).st (ρ₀ I hQ w) (H.State.init w) (H.State.init w))
    (hres : ∀ I (hQ : Q I) (out out₀ : H.Outcome), (R I hQ).halt out out₀ → H.OutRefines out₀ out)
    (hentry : S'.entry = S.entry) (hsym : S'.symbols = S.symbols) (hstr : S'.module.structs = S.module.structs)
    (hglob : S'.module.globals = S.module.globals)
    (hf : ∀ g f', S'.module.func? g = some f' → ∃ f, S.module.func? g = some f ∧
      ∀ I (hQ : Q I), FuncSimAt (HLang S.ctx I) (R I hQ) (ExecFunc (HLang S.ctx I) S.module.func?) f' f) :
    H.SecRefinesIf Q S S' := by
  have hctx : S'.ctx = S.ctx := by simp only [H.HSection.ctx, hsym, hstr, hglob]
  refine secRefinesIfH_of_conv (R := fun I hQ => (R I hQ).toRel2)
    (K := fun I hQ _ => Conv.id (R I hQ).toRel2) hctx rfl ρ₀ (fun I hQ w => ⟨.nil, hρ₀ I hQ w⟩) hres hentry
    fun g f' hg => ?_
  obtain ⟨f, hfS, hsim⟩ := hf g f' hg
  exact .inr ⟨f, hfS, fun I hQ => (funcSimAt_iff (R I hQ) g _ f' f).mpr (hsim I hQ)⟩

end Fe.Sonatina.Cfg
