import Fe.Sonatina.Cfg.Syntax
import Fe.Sonatina.Steps.Run

/-!
# The shared relational semantics of control flow (`s3/slice2/SHARED.md` §1.4)

A `Lang Y` gives a syntax `Y` its meaning: values `V`, states `St`, halting outcomes `H`, how an
operand evaluates and values bind, a relation for a statement that is not a call and one for a
terminator (relations, so that a statement may choose, as H's allocations do), and the halting
outcomes that excuse anything (`Excuse`: H's `ub` and `exhausted`; none for the machine IR).

The oracle form runs one function with its calls answered by a relation `C` (`ExecBodyO`,
`OneBlock`, `ExecBlocksO`, `ExecFuncO`): the per-function statements of every step kind fix `C`,
as link 4's do with an oracle.  None of these is mutual, so each is proved about by plain
induction.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina

/-- How a statement ends. -/
inductive SRes (V St H : Type) where
  | ok (vals : List V) (st : St)
  | halt (h : H)

/-- How a terminator ends a block. -/
inductive TRes (V St H : Type) where
  | goto (d : Nat) (st : St)
  | ret (vals : List V) (st : St)
  | halt (h : H)

/-- How a run of statements ends. -/
inductive BOut (V St H : Type) where
  | cont (env : Std.TreeMap Nat V) (st : St)
  | halt (h : H)

/-- How a run of a function ends. -/
inductive FOut (V St H : Type) where
  | ret (vals : List V) (st : St)
  | halt (h : H)

variable {F B S T : Type} {Y : Syn F B S T}

/-- The meaning of a syntax. -/
structure Lang (Y : Syn F B S T) where
  V : Type
  St : Type
  H : Type
  evalOp : Std.TreeMap Nat V → Operand → Option V
  bindV : Std.TreeMap Nat V → List (Nat × Ty) → List V → Option (Std.TreeMap Nat V)
  /-- A statement other than a call. -/
  stmt : Std.TreeMap Nat V → St → S → SRes V St H → Prop
  term : Std.TreeMap Nat V → St → T → TRes V St H → Prop
  /-- The halting outcomes that excuse any behaviour of a refining program. -/
  Excuse : H → Prop

namespace Lang

variable (L : Lang Y)

abbrev Env := Std.TreeMap Nat L.V
abbrev FO := FOut L.V L.St L.H
abbrev BO := BOut L.V L.St L.H
/-- A block state: environment, the block entered from, the block, the state. -/
abbrev BState := L.Env × Option Nat × Nat × L.St

/-- Enter block `b` from `prev`: each phi takes its operand for `prev`, all bound at once. -/
def enter (env : L.Env) (prev : Option Nat) (b : B) : Option L.Env :=
  ((Y.phis b).mapM fun φ => prev >>= Steps.inc φ >>= L.evalOp env) >>= fun vals =>
    L.bindV env ((Y.phis b).map fun φ => (φ.dst, φ.ty)) vals

end Lang

/-- Calls as a relation: callee, arguments, state, how the call ends. -/
abbrev CallRel (L : Lang Y) := String → List L.V → L.St → L.FO → Prop

/-- Statements of one function, calls answered by `C`. -/
inductive ExecBodyO (L : Lang Y) (C : CallRel L) : L.Env → List S → L.St → L.BO → Prop
  | nil {env st} : ExecBodyO L C env [] st (.cont env st)
  | step {env env' s rest st st' vs o} (h : L.stmt env st s (.ok vs st'))
      (hb : L.bindV env (Y.dsts s) vs = some env') (hr : ExecBodyO L C env' rest st' o) :
      ExecBodyO L C env (s :: rest) st o
  | halt {env s rest st x} (h : L.stmt env st s (.halt x)) : ExecBodyO L C env (s :: rest) st (.halt x)
  | call {env env' s rest st st' g as vs rs o} (hs : Y.call? s = some (g, as))
      (ha : as.mapM (L.evalOp env) = some vs) (hc : C g vs st (.ret rs st'))
      (hb : L.bindV env (Y.dsts s) rs = some env') (hr : ExecBodyO L C env' rest st' o) :
      ExecBodyO L C env (s :: rest) st o
  | callHalt {env s rest st g as vs x} (hs : Y.call? s = some (g, as))
      (ha : as.mapM (L.evalOp env) = some vs) (hc : C g vs st (.halt x)) :
      ExecBodyO L C env (s :: rest) st (.halt x)

/-- Where one block goes: on to a block state, or out of the function. -/
inductive Next (L : Lang Y) where
  | next (s : L.BState)
  | done (o : L.FO)

/-- One block of `f`, calls answered by `C`. -/
inductive OneBlock (L : Lang Y) (C : CallRel L) (f : F) : L.BState → Next L → Prop
  | goto {env env₁ env₂ prev id st st₂ st₃ b d} (hb : Y.block? f id = some b)
      (he : L.enter env prev b = some env₁)
      (hbody : ExecBodyO L C env₁ (Y.body b) st (.cont env₂ st₂))
      (ht : L.term env₂ st₂ (Y.term b) (.goto d st₃)) :
      OneBlock L C f (env, prev, id, st) (.next (env₂, some id, d, st₃))
  | ret {env env₁ env₂ prev id st st₂ st₃ b vs} (hb : Y.block? f id = some b)
      (he : L.enter env prev b = some env₁)
      (hbody : ExecBodyO L C env₁ (Y.body b) st (.cont env₂ st₂))
      (ht : L.term env₂ st₂ (Y.term b) (.ret vs st₃)) :
      OneBlock L C f (env, prev, id, st) (.done (.ret vs st₃))
  | halt {env env₁ env₂ prev id st st₂ b x} (hb : Y.block? f id = some b)
      (he : L.enter env prev b = some env₁)
      (hbody : ExecBodyO L C env₁ (Y.body b) st (.cont env₂ st₂))
      (ht : L.term env₂ st₂ (Y.term b) (.halt x)) :
      OneBlock L C f (env, prev, id, st) (.done (.halt x))
  | bodyHalt {env env₁ prev id st b x} (hb : Y.block? f id = some b)
      (he : L.enter env prev b = some env₁)
      (hbody : ExecBodyO L C env₁ (Y.body b) st (.halt x)) :
      OneBlock L C f (env, prev, id, st) (.done (.halt x))

/-- `f` from a block state, block by block, calls answered by `C`. -/
inductive ExecBlocksO (L : Lang Y) (C : CallRel L) (f : F) : L.BState → L.FO → Prop
  | next {s t o} (h : OneBlock L C f s (.next t)) (hr : ExecBlocksO L C f t o) : ExecBlocksO L C f s o
  | done {s o} (h : OneBlock L C f s (.done o)) : ExecBlocksO L C f s o

/-- `f` on `args` from state `st`, from its first block, calls answered by `C`. -/
def ExecFuncO (L : Lang Y) (C : CallRel L) (f : F) (args : List L.V) (st : L.St) (o : L.FO) :
    Prop :=
  ∃ e env, (Y.blocks f).head? = some e ∧ L.bindV {} (Y.params f) args = some env ∧
    ExecBlocksO L C f (env, none, Y.bid e, st) o

/-! ## Relations between runs (`SHARED.md` §8) -/

/-- A Kripke relation between the runs of two programs of one language, the output first and the
    input second: worlds with an extension preorder, values and states related at a world, and
    halting outcomes related outright, and environments related at a world (`env`: what a pass
    relates its output's environment to its input's by; the output binds less for a pass that
    drops bindings, `Rel.envSub`; the same one for a pass that keeps them all).  Equality, the
    machine IR's `WRel` and a block injection for H are instances (`SHARED.md` §8.3). -/
structure Rel (L : Lang Y) where
  W : Type
  le : W → W → Prop
  le_refl : ∀ ρ, le ρ ρ
  le_trans : ∀ {a b c : W}, le a b → le b c → le a c
  val : W → L.V → L.V → Prop
  st : W → L.St → L.St → Prop
  halt : L.H → L.H → Prop
  env : W → L.Env → L.Env → Prop
  val_mono : ∀ {ρ ρ' : W} {v' v : L.V}, le ρ ρ' → val ρ v' v → val ρ' v' v

/-- Environments where the output binds less, each of its values related to the input's by
    `val`: the `env` of a relation for a pass that drops bindings. -/
def Rel.envSub {L : Lang Y} {W : Type} (val : W → L.V → L.V → Prop) (ρ : W) (e' e : L.Env) :
    Prop :=
  ∀ (k : Nat) (v' : L.V), e'[k]? = some v' → ∃ v, e[k]? = some v ∧ val ρ v' v

namespace Rel

variable {L : Lang Y} (R : Rel L)

/-- Statements' results, related at an extension of the world: or the output's statement goes on and
    the input's halts in an excuse (`H`'s `ub` and `exhausted`). -/
def sres (ρ : R.W) : SRes L.V L.St L.H → SRes L.V L.St L.H → Prop
  | .ok vs' st', .ok vs st => ∃ ρ', R.le ρ ρ' ∧ List.Forall₂ (R.val ρ') vs' vs ∧ R.st ρ' st' st
  | .ok _ _, .halt h => L.Excuse h
  | .halt h', .halt h => R.halt h' h
  | _, _ => False

/-- Terminators' results: the same target, or related values, at an extension of the world. -/
def tres (ρ : R.W) : TRes L.V L.St L.H → TRes L.V L.St L.H → Prop
  | .goto d' st', .goto d st => d' = d ∧ ∃ ρ', R.le ρ ρ' ∧ R.st ρ' st' st
  | .ret vs' st', .ret vs st => ∃ ρ', R.le ρ ρ' ∧ List.Forall₂ (R.val ρ') vs' vs ∧ R.st ρ' st' st
  | .halt h', .halt h => R.halt h' h
  | _, _ => False

/-- Runs of statements' results. -/
def bres (ρ : R.W) : L.BO → L.BO → Prop
  | .cont e' st', .cont e st => ∃ ρ', R.le ρ ρ' ∧ R.env ρ' e' e ∧ R.st ρ' st' st
  | .halt h', .halt h => R.halt h' h
  | _, _ => False

/-- Functions' results. -/
def fres (ρ : R.W) : L.FO → L.FO → Prop
  | .ret vs' st', .ret vs st => ∃ ρ', R.le ρ ρ' ∧ List.Forall₂ (R.val ρ') vs' vs ∧ R.st ρ' st' st
  | .halt h', .halt h => R.halt h' h
  | _, _ => False

/-- The input's result excuses the output's, or they relate. -/
def ref (ρ : R.W) (o' o : L.FO) : Prop := (∃ x, o = .halt x ∧ L.Excuse x) ∨ R.fres ρ o' o

/-- The same for runs of statements. -/
def bref (ρ : R.W) (b' b : L.BO) : Prop := (∃ x, b = .halt x ∧ L.Excuse x) ∨ R.bres ρ b' b

variable {R}

theorem fres_weaken {ρ ρ' : R.W} {o' o : L.FO} (h : R.le ρ ρ') (ho : R.fres ρ' o' o) :
    R.fres ρ o' o := by
  cases o' <;> cases o <;> simp only [fres] at ho ⊢
  · obtain ⟨ρ'', h', hv, hs⟩ := ho
    exact ⟨ρ'', R.le_trans h h', hv, hs⟩
  · exact ho

theorem ref_weaken {ρ ρ' : R.W} {o' o : L.FO} (h : R.le ρ ρ') (ho : R.ref ρ' o' o) :
    R.ref ρ o' o := ho.imp id (fres_weaken h)

theorem bref_weaken {ρ ρ' : R.W} {b' b : L.BO} (h : R.le ρ ρ') (hb : R.bref ρ' b' b) :
    R.bref ρ b' b := by
  refine hb.imp id fun hb => ?_
  cases b' <;> cases b <;> simp only [bres] at hb ⊢
  · obtain ⟨ρ'', h', he, hs⟩ := hb
    exact ⟨ρ'', R.le_trans h h', he, hs⟩
  · exact hb

/-- The fundamental law: the instance's primitives respect the relation, and its environments
    are monotone in the world and related for the empty ones. -/
structure Fund (R : Rel L) : Prop where
  env_mono : ∀ {ρ ρ' e' e}, R.le ρ ρ' → R.env ρ e' e → R.env ρ' e' e
  env_empty : ∀ ρ, R.env ρ {} {}
  evalOp : ∀ {ρ e' e o v'}, R.env ρ e' e → L.evalOp e' o = some v' →
    ∃ v, L.evalOp e o = some v ∧ R.val ρ v' v
  bindV : ∀ {ρ e' e ds vs' vs e₁'}, R.env ρ e' e → List.Forall₂ (R.val ρ) vs' vs →
    L.bindV e' ds vs' = some e₁' → ∃ e₁, L.bindV e ds vs = some e₁ ∧ R.env ρ e₁' e₁
  stmt : ∀ {ρ e' e st' st s r'}, R.env ρ e' e → R.st ρ st' st → L.stmt e' st' s r' →
    ∃ r, L.stmt e st s r ∧ R.sres ρ r' r
  term : ∀ {ρ e' e st' st t r'}, R.env ρ e' e → R.st ρ st' st → L.term e' st' t r' →
    ∃ r, L.term e st t r ∧ R.tres ρ r' r

theorem Fund.mapM (hF : R.Fund) {ρ : R.W} {e' e : L.Env} (he : R.env ρ e' e) :
    ∀ {as : List Operand} {vs' : List L.V}, as.mapM (L.evalOp e') = some vs' →
      ∃ vs, as.mapM (L.evalOp e) = some vs ∧ List.Forall₂ (R.val ρ) vs' vs
  | [], vs', h => by simp at h; subst h; exact ⟨[], rfl, .nil⟩
  | a :: as, vs', h => by
    rw [List.mapM_cons] at h
    rcases ha : L.evalOp e' a with _ | v'
    · rw [ha] at h; simp at h
    rcases hl : as.mapM (L.evalOp e') with _ | ws'
    · rw [ha, hl] at h; simp at h
    rw [ha, hl] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨v, hv, hr⟩ := hF.evalOp he ha
    obtain ⟨ws, hws, hrs⟩ := hF.mapM he hl
    exact ⟨v :: ws, by rw [List.mapM_cons, hv, hws]; rfl, .cons hr hrs⟩

/-- Entering a block respects the relation. -/
theorem Fund.enter (hF : R.Fund) {ρ : R.W} {e' e : L.Env} (he : R.env ρ e' e) (prev : Option Nat)
    (b : B) {e₁' : L.Env} (h : L.enter e' prev b = some e₁') :
    ∃ e₁, L.enter e prev b = some e₁ ∧ R.env ρ e₁' e₁ := by
  unfold Lang.enter at h ⊢
  rcases hm : (Y.phis b).mapM (fun φ => prev >>= Steps.inc φ >>= L.evalOp e') with _ | vs'
  · rw [hm] at h; cases h
  rw [hm] at h
  have key : ∀ (ps : List Phi) {vs' : List L.V},
      ps.mapM (fun φ => prev >>= Steps.inc φ >>= L.evalOp e') = some vs' →
      ∃ vs, ps.mapM (fun φ => prev >>= Steps.inc φ >>= L.evalOp e) = some vs ∧
        List.Forall₂ (R.val ρ) vs' vs := by
    intro ps
    induction ps with
    | nil => intro vs' h; simp at h; subst h; exact ⟨[], rfl, .nil⟩
    | cons φ ps ih =>
      intro vs' h
      rw [List.mapM_cons] at h
      rcases hφ : prev >>= Steps.inc φ >>= L.evalOp e' with _ | v'
      · rw [hφ] at h; simp at h
      rcases hl : ps.mapM (fun φ => prev >>= Steps.inc φ >>= L.evalOp e') with _ | ws'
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

end Rel

/-- Two call relations answer related calls relatedly: the output's `C'`, the input's `C`. -/
def CallLe {L : Lang Y} (R : Rel L) (C' C : CallRel L) : Prop :=
  ∀ ρ g vs' vs st' st o', List.Forall₂ (R.val ρ) vs' vs → R.st ρ st' st → C' g vs' st' o' →
    ∃ o, C g vs st o ∧ R.ref ρ o' o

/-! ## The fundamental lemma: the same code from related inputs -/

section fund

variable {L : Lang Y} {R : Rel L} {C' C : CallRel L}

theorem ExecBodyO.fund (hF : R.Fund) (hC : CallLe R C' C) {e' : L.Env} {body : List S}
    {st' : L.St} {b' : L.BO} (h : ExecBodyO L C' e' body st' b') :
    ∀ ρ e st, R.env ρ e' e → R.st ρ st' st → ∃ b, ExecBodyO L C e body st b ∧ R.bref ρ b' b := by
  induction h with
  | nil => intro ρ e st he hs; exact ⟨_, .nil, .inr ⟨ρ, R.le_refl ρ, he, hs⟩⟩
  | step h hb _ ih =>
    intro ρ e st he hs
    obtain ⟨r, hr, hrel⟩ := hF.stmt he hs h
    cases r with
    | halt x => exact ⟨_, .halt hr, .inl ⟨x, rfl, hrel⟩⟩
    | ok vs st₁ =>
      obtain ⟨ρ', hle, hvs, hst⟩ := hrel
      obtain ⟨e₁, he₁, hrel₁⟩ := hF.bindV (hF.env_mono hle he) hvs hb
      obtain ⟨b, hrest, hbr⟩ := ih ρ' e₁ st₁ hrel₁ hst
      exact ⟨b, .step hr he₁ hrest, Rel.bref_weaken hle hbr⟩
  | halt h =>
    intro ρ e st he hs
    obtain ⟨r, hr, hrel⟩ := hF.stmt he hs h
    cases r with
    | ok vs st₁ => simp [Rel.sres] at hrel
    | halt x => exact ⟨_, .halt hr, .inr hrel⟩
  | call hs ha hc hb _ ih =>
    intro ρ e st he hst
    obtain ⟨vs, hvs, hrv⟩ := hF.mapM he ha
    obtain ⟨o, ho, hor⟩ := hC ρ _ _ _ _ _ _ hrv hst hc
    rcases hor with ⟨x, rfl, hx⟩ | hor
    · exact ⟨_, .callHalt hs hvs ho, .inl ⟨x, rfl, hx⟩⟩
    · cases o with
      | halt x => simp [Rel.fres] at hor
      | ret rs st₁ =>
        obtain ⟨ρ', hle, hrs, hst₁⟩ := hor
        obtain ⟨e₁, he₁, hrel₁⟩ := hF.bindV (hF.env_mono hle he) hrs hb
        obtain ⟨b, hrest, hbr⟩ := ih ρ' e₁ st₁ hrel₁ hst₁
        exact ⟨b, .call hs hvs ho he₁ hrest, Rel.bref_weaken hle hbr⟩
  | callHalt hs ha hc =>
    intro ρ e st he hst
    obtain ⟨vs, hvs, hrv⟩ := hF.mapM he ha
    obtain ⟨o, ho, hor⟩ := hC ρ _ _ _ _ _ _ hrv hst hc
    rcases hor with ⟨x, rfl, hx⟩ | hor
    · exact ⟨_, .callHalt hs hvs ho, .inl ⟨x, rfl, hx⟩⟩
    · cases o with
      | ret rs st₁ => simp [Rel.fres] at hor
      | halt x => exact ⟨_, .callHalt hs hvs ho, .inr hor⟩

end fund

/-! ## The inline form: a module's run -/

mutual

/-- Statements of a function of the module `P`, its calls run in `P`. -/
inductive ExecBody (L : Lang Y) (P : String → Option F) : L.Env → List S → L.St → L.BO → Prop
  | nil {env st} : ExecBody L P env [] st (.cont env st)
  | step {env env' s rest st st' vs o} (h : L.stmt env st s (.ok vs st'))
      (hb : L.bindV env (Y.dsts s) vs = some env') (hr : ExecBody L P env' rest st' o) :
      ExecBody L P env (s :: rest) st o
  | halt {env s rest st x} (h : L.stmt env st s (.halt x)) : ExecBody L P env (s :: rest) st (.halt x)
  | call {env env' s rest st st' g as vs rs o} (hs : Y.call? s = some (g, as))
      (ha : as.mapM (L.evalOp env) = some vs) (hc : ExecFunc L P g vs st (.ret rs st'))
      (hb : L.bindV env (Y.dsts s) rs = some env') (hr : ExecBody L P env' rest st' o) :
      ExecBody L P env (s :: rest) st o
  | callHalt {env s rest st g as vs x} (hs : Y.call? s = some (g, as))
      (ha : as.mapM (L.evalOp env) = some vs) (hc : ExecFunc L P g vs st (.halt x)) :
      ExecBody L P env (s :: rest) st (.halt x)

/-- Function `f` of the module `P` from a block state. -/
inductive ExecBlocks (L : Lang Y) (P : String → Option F) : F → L.BState → L.FO → Prop
  | goto {f env env₁ env₂ prev id st st₂ st₃ b d o} (hb : Y.block? f id = some b)
      (he : L.enter env prev b = some env₁)
      (hbody : ExecBody L P env₁ (Y.body b) st (.cont env₂ st₂))
      (ht : L.term env₂ st₂ (Y.term b) (.goto d st₃))
      (hr : ExecBlocks L P f (env₂, some id, d, st₃) o) :
      ExecBlocks L P f (env, prev, id, st) o
  | ret {f env env₁ env₂ prev id st st₂ st₃ b vs} (hb : Y.block? f id = some b)
      (he : L.enter env prev b = some env₁)
      (hbody : ExecBody L P env₁ (Y.body b) st (.cont env₂ st₂))
      (ht : L.term env₂ st₂ (Y.term b) (.ret vs st₃)) :
      ExecBlocks L P f (env, prev, id, st) (.ret vs st₃)
  | thalt {f env env₁ env₂ prev id st st₂ b x} (hb : Y.block? f id = some b)
      (he : L.enter env prev b = some env₁)
      (hbody : ExecBody L P env₁ (Y.body b) st (.cont env₂ st₂))
      (ht : L.term env₂ st₂ (Y.term b) (.halt x)) :
      ExecBlocks L P f (env, prev, id, st) (.halt x)
  | bodyHalt {f env env₁ prev id st b x} (hb : Y.block? f id = some b)
      (he : L.enter env prev b = some env₁)
      (hbody : ExecBody L P env₁ (Y.body b) st (.halt x)) :
      ExecBlocks L P f (env, prev, id, st) (.halt x)

/-- Function `g` of the module `P` on `args`. -/
inductive ExecFunc (L : Lang Y) (P : String → Option F) : String → List L.V → L.St → L.FO → Prop
  | mk {g f e env args st o} (hf : P g = some f) (he : (Y.blocks f).head? = some e)
      (hp : L.bindV {} (Y.params f) args = some env)
      (hr : ExecBlocks L P f (env, none, Y.bid e, st) o) :
      ExecFunc L P g args st o

end

section inline

variable {L : Lang Y} {P : String → Option F}

theorem ExecBodyO.inline {env : L.Env} {body : List S} {st : L.St} {b : L.BO}
    (h : ExecBodyO L (ExecFunc L P) env body st b) : ExecBody L P env body st b := by
  induction h with
  | nil => exact .nil
  | step hs hb _ ih => exact .step hs hb ih
  | halt hs => exact .halt hs
  | call hs ha hc hb _ ih => exact .call hs ha hc hb ih
  | callHalt hs ha hc => exact .callHalt hs ha hc

theorem ExecBlocksO.inline {f : F} {s : L.BState} {o : L.FO}
    (h : ExecBlocksO L (ExecFunc L P) f s o) : ExecBlocks L P f s o := by
  induction h with
  | next h₁ _ ih =>
    cases h₁ with
    | goto hb he hbody ht => exact .goto hb he hbody.inline ht ih
  | done h₁ =>
    cases h₁ with
    | ret hb he hbody ht => exact .ret hb he hbody.inline ht
    | halt hb he hbody ht => exact .thalt hb he hbody.inline ht
    | bodyHalt hb he hbody => exact .bodyHalt hb he hbody.inline

/-- A run of the oracle form, calls answered by the module, of a function of the module is a run
    of the module. -/
theorem ExecFuncO.inline {g : String} {f : F} (hf : P g = some f) {args : List L.V} {st : L.St}
    {o : L.FO} (h : ExecFuncO L (ExecFunc L P) f args st o) : ExecFunc L P g args st o := by
  obtain ⟨e, env, he, hp, hr⟩ := h
  exact .mk hf he hp hr.inline

end inline

end Fe.Sonatina.Cfg
