import Fe.Sonatina.Cfg.Sim
import Fe.Sonatina.Steps.NatMap

/-!
# Edge split, once for both stages (`s3/slice2/SHARED.md` §1.8, §2, §8)

The check of `edge_split`, written over a syntax `Y` (the machine IR's, `EdgeSplitM.lean`, which
`Steps/Validate.lean` runs, and H's, `HInst.lean`): the
output's blocks are the input's, each with the same id, phis and statements, plus new blocks `n`
that are exactly `{ jump t }`, each the target of the slots of one block `p`.  A slot of the
output targets the input's target, or a new block whose `t` is it, from that block; a phi's
operand from a new block is the input's from its predecessor.  Where the stages differ the check
takes it from its parameters: the syntax's `termRel` (the machine IR's lets a `br`/`br_table`
whose slots all go one way become a `jump`; H's does not), and `pre`, a check of the input alone
(the machine IR's dominator tree and strict SSA, which the collapse needs; nothing for H).  Any
split block whose one predecessor's slots target it is accepted, critical or not.

`edgeSplit_sim`: an accepted pair, under a relation `R` whose primitives respect it (`Rel.Fund`),
calls related by `CallLe`, and the stage's laws (`ESLang`, `ESLaws`), is a refinement: each
output run from related arguments and state is matched by an input run whose result relates or
excuses.  The laws are where the stages differ: the terminator law, with an invariant `Inv` of
the input's block states (definedness, for the machine IR's collapse; `True` for H).
`edgeSplit_funcSim`: where the laws hold for every call relation, a `FuncSim`.

The simulation: the output at an input block `b`, entered from `p'`, is the input at `b`
entered from the block `p'` stands for (`lab`: a new block stands for its predecessor); the
output at a new block `n` entered from `p` is the input entering `n`'s target from `p`, which
stays put while the output jumps.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina

variable {F B S T : Type}

/-- What the check reads of a pair of functions: the input's and the output's blocks by id, and
    for each block the output's terminator slots target, the one block they are slots of
    (`predsOf`). -/
structure ESCtx (Blk : Type) where
  B : Steps.NatMap Blk
  B' : Steps.NatMap Blk
  preds : Steps.NatMap (Option Nat)

/-- The entry of a target after one more slot to it, from the block `p`, given its entry before:
    `some p` if it had none or `some p`, none (several sources) otherwise. -/
def ESCtx.predNext (p : Nat) : Option (Option Nat) → Option Nat
  | none => some p
  | some (some q) => if q == p then some q else none
  | some none => none

/-- The sources of output slots `(block, target)`, by target, in one pass: a target's entry is
    `some p` if every slot to it is from the block `p`, none if slots from two blocks target it,
    and absent if no slot does (`predsOf_spec`). -/
def ESCtx.predsOf (slots : List (Nat × Nat)) : Steps.NatMap (Option Nat) :=
  slots.foldl (fun m s => m.insert s.2 (ESCtx.predNext s.1 (m.find? s.2))) .empty

theorem ESCtx.foldl_predNext_find (n : Nat) :
    ∀ (slots : List (Nat × Nat)) (m : Steps.NatMap (Option Nat)),
      (slots.foldl (fun m s => m.insert s.2 (ESCtx.predNext s.1 (m.find? s.2))) m).find? n =
        ((slots.filter (·.2 == n)).map (·.1)).foldl (fun o p => some (ESCtx.predNext p o))
          (m.find? n)
  | [], m => rfl
  | s :: rest, m => by
    rw [List.foldl_cons, ESCtx.foldl_predNext_find n rest, List.filter_cons]
    by_cases h : s.2 = n
    · simp [h, Steps.NatMap.find?_insert]
    · simp [h, Steps.NatMap.find?_insert, Ne.symm h]

theorem ESCtx.foldl_predNext_getD (p : Nat) : ∀ (ps : List Nat) (o : Option (Option Nat)),
    (ps.foldl (fun o q => some (ESCtx.predNext q o)) o).getD none = some p ↔
      ((o = none ∧ ps ≠ [] ∧ ∀ q ∈ ps, q = p) ∨ (o = some (some p) ∧ ∀ q ∈ ps, q = p))
  | [], o => by
    cases o with
    | none => simp
    | some e => simp [eq_comm]
  | q :: rest, o => by
    rw [List.foldl_cons, ESCtx.foldl_predNext_getD p rest]
    rcases o with _ | _ | r <;> simp [ESCtx.predNext]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, h1.symm.trans h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1.trans h2.symm, h1⟩, h3⟩

/-- `predsOf slots` maps `n` to `some p` exactly where `p` is the one block with a slot to `n`. -/
theorem ESCtx.predsOf_spec (slots : List (Nat × Nat)) (n p : Nat) :
    ((ESCtx.predsOf slots).find? n).getD none = some p ↔
      (p, n) ∈ slots ∧ ∀ q, (q, n) ∈ slots → q = p := by
  have key : ∀ q, q ∈ (slots.filter (·.2 == n)).map (·.1) ↔ (q, n) ∈ slots := fun q => by
    simp only [List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hm, hb⟩, rfl⟩
      simp only at hb
      subst hb
      exact hm
    · intro h
      exact ⟨(q, n), ⟨h, rfl⟩, rfl⟩
  unfold ESCtx.predsOf
  rw [ESCtx.foldl_predNext_find, Steps.NatMap.find?_empty, ESCtx.foldl_predNext_getD]
  simp only [reduceCtorEq, false_and, or_false, true_and]
  constructor
  · rintro ⟨hne, hall⟩
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
    have := hall q hq
    subst this
    exact ⟨(key q).1 hq, fun q' hq' => hall q' ((key q').2 hq')⟩
  · rintro ⟨hp, hall⟩
    exact ⟨List.ne_nil_of_mem ((key p).2 hp), fun q hq => hall q ((key q).1 hq)⟩

def ESCtx.of (Y : Syn F B S T) (f f' : F) : ESCtx B :=
  ⟨.ofListBy Y.bid (Y.blocks f), .ofListBy Y.bid (Y.blocks f'),
    ESCtx.predsOf ((Y.blocks f').flatMap fun b => (Y.succs (Y.term b)).map (Y.bid b, ·))⟩

namespace ESCtx

variable (Y : Syn F B S T) (X : ESCtx B)

/-- An input block. -/
def orig (id : Nat) : Bool := (X.B.find? id).isSome

/-- The one block whose output slots target `n` (one or more of them): `predOf_of`. -/
def predOf (n : Nat) : Option Nat := (X.preds.find? n).getD none

/-- In the context of a pair of functions, `p` is `predOf n` exactly where some output slot of
    block `p` targets `n`, and every output slot targeting `n` is of `p`. -/
theorem predOf_of (f f' : F) (n p : Nat) :
    (ESCtx.of Y f f').predOf n = some p ↔
      (p, n) ∈ (Y.blocks f').flatMap (fun b => (Y.succs (Y.term b)).map (Y.bid b, ·)) ∧
        ∀ q, (q, n) ∈ (Y.blocks f').flatMap (fun b => (Y.succs (Y.term b)).map (Y.bid b, ·)) →
          q = p :=
  ESCtx.predsOf_spec _ n p

/-- `n` is a new block that only jumps to the input block `t`. -/
def split (n t : Nat) : Bool :=
  !X.orig n && X.orig t && match X.B'.find? n with
    | some nb => (Y.phis nb).isEmpty && (Y.body nb).isEmpty && Y.jumpTo (Y.term nb) (· == t)
    | none => false

/-- The input block an output block stands for as a predecessor. -/
def lab (p : Nat) : Option Nat := if X.orig p then some p else X.predOf p

/-- An output slot of block `b` targeting `t'` where the input's targets `t`. -/
def tgt (b t' t : Nat) : Bool := (t' == t && X.orig t) || (X.split Y t' t && X.predOf t' == some b)

/-- An output phi against the input's: same value and type, and each operand the input's from
    the block its predecessor stands for. -/
def phiOk (p' p : Phi) : Bool :=
  p'.dst == p.dst && decide (p'.ty = p.ty) && p'.incoming.all fun (o, q') =>
    match X.lab q' with
    | some q => decide ((p.incoming.find? (·.2 == q)).map (·.1) = some o)
    | none => false

def phisOk : List Phi → List Phi → Bool
  | [], [] => true
  | p' :: ps', p :: ps => X.phiOk p' p && phisOk ps' ps
  | _, _ => false

/-- An output block: an input block's, or a new one. -/
def blockOk [DecidableEq S] (b' : B) : Bool :=
  match X.B.find? (Y.bid b') with
  | some b => decide (Y.body b' = Y.body b) && X.phisOk (Y.phis b') (Y.phis b) &&
    Y.termRel (X.tgt Y (Y.bid b)) (Y.term b') (Y.term b)
  | none => Y.jumpTo (Y.term b') (X.split Y (Y.bid b')) && (X.predOf (Y.bid b')).any X.orig

end ESCtx

/-- The check of an edge split of `f` to `f'`, with the stage's check `pre` of the input. -/
def checkEdgeSplit (Y : Syn F B S T) [DecidableEq S] (pre : F → Bool) (f f' : F) : Bool :=
  let X := ESCtx.of Y f f'
  Y.name f' == Y.name f && decide (Y.params f' = Y.params f) &&
    (match (Y.blocks f).head?, (Y.blocks f').head? with
      | some e, some e' => Y.bid e == Y.bid e'
      | _, _ => false) &&
    pre f && (Y.blocks f').all (X.blockOk Y)

/-! ## Laws -/

variable {Y : Syn F B S T}

/-- One world; equal values, states and outcomes; environments related by `env`. -/
def Rel.eqWith (L : Lang Y) (env : L.Env → L.Env → Prop) : Rel L where
  W := Unit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  val _ := Eq
  st _ := Eq
  halt := Eq
  env _ := env
  val_mono _ h := h

/-- Equality: the environments are equal too. -/
abbrev Rel.eq (L : Lang Y) : Rel L := Rel.eqWith L Eq

/-- Environments where the output binds less, with equal values (`Rel.envSub` for equality). -/
def Rel.subEnv (L : Lang Y) : L.Env → L.Env → Prop := Rel.envSub (fun _ : Unit => Eq) ()

/-- Equality of values, states and outcomes, where the output's environment binds less: the
    relation of a pass that drops bindings. -/
abbrev Rel.eqSub (L : Lang Y) : Rel L := Rel.eqWith L (Rel.subEnv L)

theorem Rel.forall₂_eq {α : Type} : ∀ l : List α, List.Forall₂ Eq l l
  | [] => .nil
  | _ :: l => .cons rfl (Rel.forall₂_eq l)

theorem Rel.eqWith_vals {L : Lang Y} {E : L.Env → L.Env → Prop} {ρ : Unit} :
    ∀ {vs' vs : List L.V}, List.Forall₂ ((Rel.eqWith L E).val ρ) vs' vs → vs' = vs
  | [], [], .nil => rfl
  | a :: _, b :: _, .cons h hs => by
    have h' : a = b := h
    rw [h', Rel.eqWith_vals hs]

/-- The environments `Rel.eqSub` relates: the output's bindings are the input's. -/
theorem Rel.eqSub_env {L : Lang Y} {ρ : Unit} {e' e : L.Env} (h : (Rel.eqSub L).env ρ e' e) :
    ∀ (k : Nat) (v : L.V), e'[k]? = some v → e[k]? = some v := fun k v hk => by
  obtain ⟨w, hw, hvw⟩ := h k v hk
  have hvw' : v = w := hvw
  rw [hvw']
  exact hw

theorem Rel.eqSub_env_of {L : Lang Y} {ρ : Unit} {e' e : L.Env}
    (h : ∀ (k : Nat) (v : L.V), e'[k]? = some v → e[k]? = some v) : (Rel.eqSub L).env ρ e' e :=
  fun k v hk => ⟨v, h k v hk, rfl⟩

theorem Rel.eqWith_sres {L : Lang Y} {E : L.Env → L.Env → Prop} {ρ : Unit}
    (r : SRes L.V L.St L.H) : (Rel.eqWith L E).sres ρ r r := by
  cases r with
  | ok vs st => exact ⟨(), trivial, Rel.forall₂_eq vs, rfl⟩
  | halt h => exact rfl

theorem Rel.eqWith_tres {L : Lang Y} {E : L.Env → L.Env → Prop} {ρ : Unit}
    (r : TRes L.V L.St L.H) : (Rel.eqWith L E).tres ρ r r := by
  cases r with
  | goto d st => exact ⟨rfl, (), trivial, rfl⟩
  | ret vs st => exact ⟨(), trivial, Rel.forall₂_eq vs, rfl⟩
  | halt h => exact rfl

theorem Rel.eqWith_fres {L : Lang Y} {E : L.Env → L.Env → Prop} {ρ : Unit} {o' o : L.FO}
    (h : (Rel.eqWith L E).fres ρ o' o) : o' = o := by
  cases o' with
  | ret vs' st' =>
    cases o with
    | ret vs st =>
      obtain ⟨_, _, hv, hs⟩ := h
      have hs' : st' = st := hs
      rw [Rel.eqWith_vals hv, hs']
    | halt x => exact h.elim
  | halt x' =>
    cases o with
    | ret vs st => exact h.elim
    | halt x =>
      have h' : x' = x := h
      rw [h']

/-- Equality satisfies the fundamental law in every language: the same inputs, the same
    derivation. -/
theorem Rel.eq_fund (L : Lang Y) : (Rel.eq L).Fund where
  env_mono _ he := he
  env_empty _ := rfl
  evalOp {ρ e' e o v'} he h := by
    obtain rfl : e' = e := he
    exact ⟨v', h, rfl⟩
  bindV {ρ e' e ds vs' vs e₁'} he hvs h := by
    obtain rfl : e' = e := he
    obtain rfl := Rel.eqWith_vals hvs
    exact ⟨e₁', h, rfl⟩
  stmt {ρ e' e st' st s r'} he hs h := by
    obtain rfl : e' = e := he
    obtain rfl : st' = st := hs
    exact ⟨r', h, Rel.eqWith_sres r'⟩
  term {ρ e' e st' st t r'} he hs h := by
    obtain rfl : e' = e := he
    obtain rfl : st' = st := hs
    exact ⟨r', h, Rel.eqWith_tres r'⟩

/-- A terminator's result against another's, targets related by `P`, the rest as `Rel.tres`. -/
def Rel.tgo {L : Lang Y} (R : Rel L) (P : Nat → Nat → Prop) (ρ : R.W) :
    TRes L.V L.St L.H → TRes L.V L.St L.H → Prop
  | .goto d' st', .goto d st => P d' d ∧ ∃ ρ', R.le ρ ρ' ∧ R.st ρ' st' st
  | .ret vs' st', .ret vs st => ∃ ρ', R.le ρ ρ' ∧ List.Forall₂ (R.val ρ') vs' vs ∧ R.st ρ' st' st
  | .halt h', .halt h => R.halt h' h
  | _, _ => False

/-- What edge split needs of a language: binding nothing keeps the environment, and a `jump`
    goes to its target in the same state. -/
structure ESLang (L : Lang Y) : Prop where
  bindV_nil : ∀ e, L.bindV e [] [] = some e
  jump : ∀ {t : T} {k : Nat → Bool}, Y.jumpTo t k = true →
    ∃ d, k d = true ∧ ∀ e st r, L.term e st t r → r = .goto d st

/-- What edge split needs of a relation `R`, the input `f`, its calls `C` and an invariant `Inv`
    of its block states: the fundamental law; terminators `termRel P` relates run, from related
    environments and states, to results with targets related by `P`, where the input reached
    its terminator from a block state with `Inv`; and `Inv` goes on along the input's blocks. -/
structure ESLaws (L : Lang Y) (R : Rel L) (C : CallRel L) (f : F) (Inv : L.BState → Prop) :
    Prop where
  fund : R.Fund
  term : ∀ {P : Nat → Nat → Bool} {ρ : R.W} {e e₁ e₂ e₂' : L.Env} {prev : Option Nat} {id : Nat}
    {st st₂ st₂' : L.St} {b : B} {t' : T} {r' : TRes L.V L.St L.H},
    Inv (e, prev, id, st) → Y.block? f id = some b → L.enter e prev b = some e₁ →
    ExecBodyO L C e₁ (Y.body b) st (.cont e₂ st₂) → Y.termRel P t' (Y.term b) = true →
    R.env ρ e₂' e₂ → R.st ρ st₂' st₂ → L.term e₂' st₂' t' r' →
    ∃ r, L.term e₂ st₂ (Y.term b) r ∧ R.tgo (fun d' d => P d' d = true) ρ r' r
  inv : ∀ {s t : L.BState}, Inv s → OneBlock L C f s (.next t) → Inv t

/-! ## One block, by parts -/

/-- Where a block goes, from block `id`, by its terminator's result in the environment `e`. -/
def Next.ofT {L : Lang Y} (id : Nat) (e : L.Env) : TRes L.V L.St L.H → Next L
  | .goto d st => .next (e, some id, d, st)
  | .ret vs st => .done (.ret vs st)
  | .halt x => .done (.halt x)

theorem OneBlock.of_term {L : Lang Y} {C : CallRel L} {f : F} {e e₁ e₂ : L.Env}
    {p : Option Nat} {id : Nat} {st st₂ : L.St} {b : B} {r : TRes L.V L.St L.H}
    (hb : Y.block? f id = some b) (he : L.enter e p b = some e₁)
    (hbody : ExecBodyO L C e₁ (Y.body b) st (.cont e₂ st₂)) (ht : L.term e₂ st₂ (Y.term b) r) :
    OneBlock L C f (e, p, id, st) (Next.ofT id e₂ r) := by
  cases r with
  | goto d st₃ => exact .goto hb he hbody ht
  | ret vs st₃ => exact .ret hb he hbody ht
  | halt x => exact .halt hb he hbody ht

/-- One block is its entry, its statements, and their halt or the terminator's result. -/
theorem OneBlock.parts {L : Lang Y} {C : CallRel L} {f : F} {e : L.Env} {p : Option Nat}
    {id : Nat} {st : L.St} {n : Next L} (h : OneBlock L C f (e, p, id, st) n) :
    ∃ b e₁, Y.block? f id = some b ∧ L.enter e p b = some e₁ ∧
      ((∃ x, ExecBodyO L C e₁ (Y.body b) st (.halt x) ∧ n = .done (.halt x)) ∨
       ∃ e₂ st₂ r, ExecBodyO L C e₁ (Y.body b) st (.cont e₂ st₂) ∧ L.term e₂ st₂ (Y.term b) r ∧
         n = Next.ofT id e₂ r) := by
  cases h with
  | goto hb he hbody ht => exact ⟨_, _, hb, he, .inr ⟨_, _, _, hbody, ht, rfl⟩⟩
  | ret hb he hbody ht => exact ⟨_, _, hb, he, .inr ⟨_, _, _, hbody, ht, rfl⟩⟩
  | halt hb he hbody ht => exact ⟨_, _, hb, he, .inr ⟨_, _, _, hbody, ht, rfl⟩⟩
  | bodyHalt hb he hbody => exact ⟨_, _, hb, he, .inl ⟨_, hbody, rfl⟩⟩

/-! ## Soundness -/

namespace ESCtx

theorem find_B (f f' : F) (id : Nat) : (ESCtx.of Y f f').B.find? id = Y.block? f id := by
  simp only [ESCtx.of, Steps.NatMap.find?_ofListBy, Syn.block?]

theorem find_B' (f f' : F) (id : Nat) : (ESCtx.of Y f f').B'.find? id = Y.block? f' id := by
  simp only [ESCtx.of, Steps.NatMap.find?_ofListBy, Syn.block?]

variable {X : ESCtx B}

theorem phisOk_forall₂ :
    ∀ {ps' ps : List Phi}, X.phisOk ps' ps = true →
      List.Forall₂ (fun p' p => X.phiOk p' p = true) ps' ps
  | [], [], _ => .nil
  | p' :: ps', p :: ps, h => by
    simp only [ESCtx.phisOk, Bool.and_eq_true] at h
    exact .cons h.1 (phisOk_forall₂ h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [ESCtx.phisOk] at h

theorem phisOk_dsts :
    ∀ {ps' ps : List Phi}, X.phisOk ps' ps = true →
      ps'.map (fun phi => (phi.dst, phi.ty)) = ps.map (fun phi => (phi.dst, phi.ty))
  | [], [], _ => rfl
  | p' :: ps', p :: ps, h => by
    simp only [ESCtx.phisOk, ESCtx.phiOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [List.map_cons, h.1.1.1, h.1.1.2, phisOk_dsts h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [ESCtx.phisOk] at h

/-- A phi the check accepts takes, from an output block, the input's operand from the block it
    stands for. -/
theorem phi_inc {p' p : Phi} (h : X.phiOk p' p = true) {q' : Nat} {o : Operand}
    (hi : Steps.inc p' q' = some o) : ∃ q, X.lab q' = some q ∧ Steps.inc p q = some o := by
  simp only [ESCtx.phiOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨_, hinc⟩ := h
  unfold Steps.inc at hi
  obtain ⟨⟨o₁, q₁⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp hi
  have hq : q₁ = q' := by simpa using List.find?_some hf
  subst hq
  have hl := hinc _ (List.mem_of_find?_eq_some hf)
  simp only at hl
  rcases hlab : X.lab q₁ with _ | q
  · rw [hlab] at hl; cases hl
  rw [hlab] at hl
  simp only [decide_eq_true_eq] at hl
  exact ⟨q, rfl, hl⟩

theorem blockOk_orig [DecidableEq S] {b' b : B} (h : X.blockOk Y b' = true)
    (hb : X.B.find? (Y.bid b') = some b) :
    Y.body b' = Y.body b ∧ X.phisOk (Y.phis b') (Y.phis b) = true ∧
      Y.termRel (X.tgt Y (Y.bid b)) (Y.term b') (Y.term b) = true := by
  simp only [ESCtx.blockOk, hb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Where a slot the check accepts goes. -/
theorem pos_of_tgt {b d' d : Nat} (hb : X.orig b = true) (h : X.tgt Y b d' d = true) :
    (X.orig d' = true ∧ d = d' ∧ (some b).bind X.lab = some b) ∨
      (∃ p, X.split Y d' d = true ∧ X.predOf d' = some p ∧ some b = some p ∧ some b = some p) := by
  unfold ESCtx.tgt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, ho⟩ | ⟨hs, hp⟩
  · exact .inl ⟨ho, rfl, by simp [ESCtx.lab, hb]⟩
  · exact .inr ⟨b, hs, hp, rfl, rfl⟩

end ESCtx

/-- Entering a block whose phis the check accepts, from related environments, relates to
    entering the input's from the block its predecessor stands for. -/
theorem ESCtx.enter_rel {L : Lang Y} {R : Rel L} (hF : R.Fund) {X : ESCtx B} {b' b : B}
    (h : X.phisOk (Y.phis b') (Y.phis b) = true) {ρ : R.W} {e' e : L.Env} (he : R.env ρ e' e)
    (prev' : Option Nat) {e₁' : L.Env} (h₁ : L.enter e' prev' b' = some e₁') :
    ∃ e₁, L.enter e (prev'.bind X.lab) b = some e₁ ∧ R.env ρ e₁' e₁ := by
  unfold Lang.enter at h₁ ⊢
  rw [ESCtx.phisOk_dsts h] at h₁
  have key : ∀ {ps' ps : List Phi}, List.Forall₂ (fun p' p => X.phiOk p' p = true) ps' ps →
      ∀ {vs' : List L.V}, ps'.mapM (fun φ => prev' >>= Steps.inc φ >>= L.evalOp e') = some vs' →
      ∃ vs, ps.mapM (fun φ => prev'.bind X.lab >>= Steps.inc φ >>= L.evalOp e) = some vs ∧
        List.Forall₂ (R.val ρ) vs' vs := by
    intro ps' ps hps
    induction hps with
    | nil => intro vs' h; simp at h; subst h; exact ⟨[], rfl, .nil⟩
    | @cons p' p ps' ps hp _ ih =>
      intro vs' h
      rw [List.mapM_cons] at h
      rcases hφ : prev' >>= Steps.inc p' >>= L.evalOp e' with _ | v'
      · rw [hφ] at h; simp at h
      rcases hl : ps'.mapM (fun φ => prev' >>= Steps.inc φ >>= L.evalOp e') with _ | ws'
      · rw [hφ, hl] at h; simp at h
      rw [hφ, hl] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      obtain ⟨ws, hws, hrs⟩ := ih hl
      rcases prev' with _ | q'
      · simp at hφ
      rcases hi : Steps.inc p' q' with _ | o
      · simp [hi] at hφ
      simp only [Option.bind_eq_bind, Option.bind_some, hi] at hφ
      obtain ⟨q, hq, hi₀⟩ := ESCtx.phi_inc hp hi
      obtain ⟨v, hv, hr⟩ := hF.evalOp he hφ
      refine ⟨v :: ws, ?_, .cons hr hrs⟩
      rw [List.mapM_cons, hws]
      simp [hq, hi₀, hv]
  obtain ⟨vs', hvs', hb⟩ : ∃ vs', (Y.phis b').mapM (fun φ => prev' >>= Steps.inc φ >>= L.evalOp e') = some vs' ∧
      L.bindV e' ((Y.phis b).map fun φ => (φ.dst, φ.ty)) vs' = some e₁' := by
    rcases hm : (Y.phis b').mapM (fun φ => prev' >>= Steps.inc φ >>= L.evalOp e') with _ | vs'
    · rw [hm] at h₁; cases h₁
    rw [hm] at h₁
    exact ⟨vs', rfl, h₁⟩
  obtain ⟨vs, hvs, hr⟩ := key (ESCtx.phisOk_forall₂ h) hvs'
  rw [hvs]
  exact hF.bindV he hr hb

variable [DecidableEq S]

/-- An edge split is a refinement, from related arguments and states, with calls related, where
    the laws hold and the input's entry state satisfies the invariant. -/
theorem edgeSplit_sim {L : Lang Y} {pre : F → Bool} {f f' : F}
    (hc : checkEdgeSplit Y pre f f' = true) (hL : ESLang L) {R : Rel L} {C' C : CallRel L}
    (hC : CallLe R C' C) {Inv : L.BState → Prop} (hw : ESLaws L R C f Inv) {ρ : R.W}
    {args' args : List L.V} {st' st : L.St} {o' : L.FO}
    (ha : List.Forall₂ (R.val ρ) args' args) (hs : R.st ρ st' st)
    (hi : ∀ e env, (Y.blocks f).head? = some e → L.bindV {} (Y.params f) args = some env →
      Inv (env, none, Y.bid e, st))
    (h : ExecFuncO L C' f' args' st' o') :
    ∃ o, ExecFuncO L C f args st o ∧ R.ref ρ o' o := by
  simp only [checkEdgeSplit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨_, hparams⟩, hentry⟩, _⟩, hblocks⟩ := hc
  generalize hX : ESCtx.of Y f f' = X at hblocks
  have fB : ∀ id, X.B.find? id = Y.block? f id := fun id => by rw [← hX]; exact ESCtx.find_B f f' id
  have fB' : ∀ id, X.B'.find? id = Y.block? f' id := fun id => by
    rw [← hX]; exact ESCtx.find_B' f f' id
  -- The simulation: the output at an input block or at a new one, with the input's invariant.
  let Q : L.BState → L.BState → Prop := fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ =>
    ∃ ρ', R.le ρ ρ' ∧ R.env ρ' e' e ∧ R.st ρ' st' st ∧ Inv (e, p, b, st) ∧
      ((X.orig b' = true ∧ b = b' ∧ p'.bind X.lab = p) ∨
       (∃ q, X.split Y b' b = true ∧ X.predOf b' = some q ∧ p' = some q ∧ p = some q))
  have sim : Sim L C' C f' f Q (R.fres ρ) := by
    rintro ⟨e', p', b', st₁'⟩ ⟨e, p, b, st₁⟩ n' ⟨ρ₁, hle, he, hst, hinv, hpos⟩ h₁
    rcases hpos with ⟨horig, hbe, hprev⟩ | ⟨q, hsplit, hpred, rfl, rfl⟩
    · -- An input block: the same statements, the terminator slot by slot.
      subst b
      subst p
      obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
      have hobid : Y.bid ob = b' := by simpa using List.find?_some hob
      obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp horig
      have hok := hblocks ob (List.mem_of_find?_eq_some hob)
      obtain ⟨hbody, hphis, hterm⟩ := ESCtx.blockOk_orig hok (by rw [hobid]; exact hbb)
      have hbb' : Y.block? f b' = some bb := by rw [← fB]; exact hbb
      have hbbid : Y.bid bb = b' := by simpa using List.find?_some hbb'
      rw [hbbid] at hterm
      obtain ⟨e₁, he₁, hr₁⟩ := ESCtx.enter_rel hw.fund hphis he p' he₁'
      rcases hrest with ⟨x', hbody', rfl⟩ | ⟨e₂', st₂', r', hbody', ht', rfl⟩
      · rw [hbody] at hbody'
        obtain ⟨bo, hbo, hbr⟩ := hbody'.fund hw.fund hC ρ₁ e₁ st₁ hr₁ hst
        rcases hbr with ⟨x, rfl, hx⟩ | hbr
        · exact .inl ⟨x, hx, .done (.bodyHalt hbb' he₁ hbo)⟩
        cases bo with
        | cont _ _ => simp [Rel.bres] at hbr
        | halt x => exact .inr ⟨_, .done (.bodyHalt hbb' he₁ hbo), hbr⟩
      · rw [hbody] at hbody'
        obtain ⟨bo, hbo, hbr⟩ := hbody'.fund hw.fund hC ρ₁ e₁ st₁ hr₁ hst
        rcases hbr with ⟨x, rfl, hx⟩ | hbr
        · exact .inl ⟨x, hx, .done (.bodyHalt hbb' he₁ hbo)⟩
        cases bo with
        | halt x => simp [Rel.bres] at hbr
        | cont e₂ st₂ =>
          obtain ⟨ρ₂, hle₂, he₂, hst₂⟩ := hbr
          obtain ⟨r, hr, hrr⟩ := hw.term hinv hbb' he₁ hbo hterm he₂ hst₂ ht'
          cases r' with
          | goto d' st₃' =>
            cases r with
            | goto d st₃ =>
              obtain ⟨htg, ρ₃, hle₃, hst₃⟩ := hrr
              have h₂ := OneBlock.goto hbb' he₁ hbo hr
              exact .inr ⟨_, ⟨ρ₃, R.le_trans hle (R.le_trans hle₂ hle₃), hw.fund.env_mono hle₃ he₂,
                hst₃, hw.inv hinv h₂, ESCtx.pos_of_tgt horig htg⟩, fun o ho => .next h₂ ho⟩
            | ret _ _ => exact hrr.elim
            | halt _ => exact hrr.elim
          | ret vs' st₃' =>
            cases r with
            | ret vs st₃ =>
              obtain ⟨ρ₃, hle₃, hvs, hst₃⟩ := hrr
              exact .inr ⟨_, .done (.ret hbb' he₁ hbo hr), ρ₃,
                R.le_trans hle (R.le_trans hle₂ hle₃), hvs, hst₃⟩
            | goto _ _ => exact hrr.elim
            | halt _ => exact hrr.elim
          | halt x' =>
            cases r with
            | halt x => exact .inr ⟨_, .done (.halt hbb' he₁ hbo hr), hrr⟩
            | goto _ _ => exact hrr.elim
            | ret _ _ => exact hrr.elim
    · -- A new block `b'` from `q`: the input, entering `b` from `q`, stays put.
      obtain ⟨nb, e₁', hnb, he₁', hrest⟩ := h₁.parts
      have hs' := hsplit
      simp only [ESCtx.split, Bool.and_eq_true, Bool.not_eq_true'] at hs'
      obtain ⟨⟨hno, hob⟩, hfind⟩ := hs'
      rw [fB', hnb] at hfind
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hfind
      obtain ⟨⟨hph, hbo⟩, hj⟩ := hfind
      have he₁e : e₁' = e' := by
        unfold Lang.enter at he₁'
        rw [hph] at he₁'
        simpa [hL.bindV_nil] using he₁'.symm
      subst he₁e
      obtain ⟨d, hd, hterm⟩ := hL.jump hj
      simp only [beq_iff_eq] at hd
      subst b
      rcases hrest with ⟨x', hbody', _⟩ | ⟨e₂', st₂', r', hbody', ht', rfl⟩
      · rw [hbo] at hbody'; cases hbody'
      · rw [hbo] at hbody'
        cases hbody'
        cases hterm _ _ _ ht'
        refine .inr ⟨(e, some q, d, st₁), ⟨ρ₁, hle, he, hst, hinv, .inl ⟨hob, rfl, ?_⟩⟩,
          fun o ho => ho⟩
        simp [ESCtx.lab, hno, hpred]
  -- The entry.
  obtain ⟨e₀', env', he₀', hp', hr'⟩ := h
  rcases hh : (Y.blocks f).head? with _ | e₀
  · rw [hh] at hentry; simp at hentry
  rw [hh, he₀'] at hentry
  simp only [beq_iff_eq] at hentry
  rw [hparams] at hp'
  obtain ⟨env, hp, henv⟩ := hw.fund.bindV (hw.fund.env_empty ρ) ha hp'
  have horig : X.orig (Y.bid e₀') = true := by
    have : (Y.block? f (Y.bid e₀)).isSome = true :=
      List.find?_isSome.mpr ⟨e₀, List.mem_of_mem_head? hh, by simp⟩
    rw [ESCtx.orig, fB, ← hentry]
    exact this
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env, none, Y.bid e₀, st)
    ⟨ρ, R.le_refl ρ, henv, hs, hi e₀ env hh hp, .inl ⟨horig, hentry, rfl⟩⟩
  exact ⟨o, ⟨e₀, env, hh, hp, ho⟩, hor⟩

/-- Where the laws hold for every call relation, with no invariant, an accepted edge split is a
    `FuncSim`. -/
theorem edgeSplit_funcSim {L : Lang Y} {pre : F → Bool} {f f' : F}
    (hc : checkEdgeSplit Y pre f f' = true) (hL : ESLang L) {R : Rel L}
    (hw : ∀ C, ESLaws L R C f fun _ => True) : FuncSim L R f' f :=
  fun _ _ hC _ _ _ _ _ _ ha hs h => edgeSplit_sim hc hL hC (hw _) ha hs (fun _ _ _ _ => trivial) h

end Fe.Sonatina.Cfg
