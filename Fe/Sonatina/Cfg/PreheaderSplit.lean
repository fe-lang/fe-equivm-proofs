import Fe.Sonatina.Cfg.AddFresh

/-!
# Inserting a block with phis in front of a block is a refinement (`s3/licm`, created preheaders)

`g` is `f` with new blocks `P`, each `{ phis := ψ; body := []; term := jump t }` with `t` a block of `f`, in front of `t`: some blocks
`Q` of `f` (`P`'s predecessors in `g`: the blocks whose terminator has a slot to `P`) go to `P` where `f`'s go to `t`.  `P`'s phis carry
what `t`'s phis took from the `Q`s, and `t`'s phis take `P`'s in place of the entries from the `Q`s.  This is what `licm` does when a
loop has no preheader: the preheader `P` is created in front of the header `t`, with a phi `ψᵢ` for each header phi `φᵢ` that has an
entry from outside the loop, and the outside blocks `Q` are retargeted to it.

`EdgeSplit.lean` (`checkEdgeSplit`) is the same refinement for a block `{ jump t }` without phis, inserted on the slots of one block.
Its frame (`ESCtx`, `ESLang`, `ESLaws`) is tied to that shape: a new block has one predecessor (`predOf`), the output's and the input's
environments are equal (`Rel.eq`), and the phis of `t` take, from the new block, the input's operand from the block the new one stands
for.  Here a new block has several predecessors and binds the names `ψ`, which `t`'s phis read, so the output's environment has more
bindings (`AddFresh.Ext`: the two agree on the names of `f`) and an operand of `t`'s phi from `P` reads `ψᵢ`, whose value is the input's
operand from the block `P` was entered from.  So the simulation is written here, over `Sim`, with its own relation.

`preheaderOk f g` is the check, `preheaderSplit_sim` the soundness: `FuncSim (HLang c I) (Rel.eqSub (HLang c I)) g f`, for every
context and execution environment.

**The simulation.**  The output at a block of `f`, entered from a block of `f`, is the input at the same block entered from the same
block; the output at a block `P` of `g` that `f` does not have, entered from `Q`, is the input at `P`'s target entering it from `Q`
(the input does not move while the output does `P`'s entry and `jump`); the output at `t` entered from `P`, which was entered from `Q`,
is the input at `t` entered from `Q`.  What the output's `ψ`s hold on entering `t` from `P` is, for each `ψ`, the input's operand of
`ψ` from `Q`, in the input's environment (`Prev`).
-/

namespace Fe.Sonatina.Cfg.PreheaderSplit

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AddFresh
open Fe.Sonatina.Stage3.Place

/-! ## The check -/

/-- The sources of the slots `(block, target)`, by target, in one pass. -/
def predsOf (slots : List (Nat × Nat)) : Steps.NatMap (List Nat) :=
  slots.foldl (fun m s => m.insert s.2 (s.1 :: (m.find? s.2).getD [])) .empty

/-- `predsOf`'s pass from any map: the sources already there, and the slots'. -/
theorem mem_foldl_predsOf (n q : Nat) :
    ∀ (slots : List (Nat × Nat)) (m : Steps.NatMap (List Nat)),
      q ∈ ((slots.foldl (fun m s => m.insert s.2 (s.1 :: (m.find? s.2).getD [])) m).find? n).getD [] ↔
        ((q, n) ∈ slots ∨ q ∈ (m.find? n).getD [])
  | [], m => by simp
  | (a, b) :: rest, m => by
    rw [List.foldl_cons, mem_foldl_predsOf n q rest]
    simp only [Steps.NatMap.find?_insert, List.mem_cons, Prod.mk.injEq]
    by_cases h : n = b
    · subst h
      simp only [ite_true, Option.getD_some, List.mem_cons]
      tauto
    · simp only [h, ite_false]
      tauto

/-- `q` is in `predsOf slots` at `n` exactly where `(q, n)` is a slot. -/
theorem mem_predsOf (slots : List (Nat × Nat)) (n q : Nat) :
    q ∈ ((predsOf slots).find? n).getD [] ↔ (q, n) ∈ slots := by
  unfold predsOf
  rw [mem_foldl_predsOf]
  simp

/-- What the check reads of a pair of functions: the ids `f` names, the blocks of `f` and of `g` by id, and by target the blocks of `g`
    with a slot to it. -/
structure Ctx where
  /-- The ids `f` names (`HFunc.ids`). -/
  ids : List Nat
  /-- The blocks of `f`, by id. -/
  B : Steps.NatMap HBlock
  /-- The blocks of `g`, by id. -/
  B' : Steps.NatMap HBlock
  /-- For each target, the blocks of `g` with a slot to it (`predsOf`). -/
  preds : Steps.NatMap (List Nat)

/-- The context of `f` and `g`. -/
def Ctx.of (f g : HFunc) : Ctx :=
  ⟨f.ids, .ofListBy (·.id) f.blocks, .ofListBy (·.id) g.blocks,
    predsOf (g.blocks.flatMap fun b => b.term.succs.map (b.id, ·))⟩

namespace Ctx

variable (X : Ctx)

/-- A block of `f`. -/
def orig (id : Nat) : Bool := (X.B.find? id).isSome

/-- The blocks of `g` with a slot to `n`. -/
def predsL (n : Nat) : List Nat := (X.preds.find? n).getD []

/-- `n` is a new block that only jumps to the block `t` of `f`. -/
def split (n t : Nat) : Bool :=
  !X.orig n && X.orig t && match X.B'.find? n with
    | some nb => nb.body.isEmpty && decide (nb.term = .base (.jump t))
    | none => false

/-- An output slot targeting `t'` where the input's targets `t`: the same block of `f`, or a new block that jumps to it. -/
def tgt (t' t : Nat) : Bool := (t' == t && X.orig t) || X.split t' t

/-- `g`'s block `q` has a slot to a new block that jumps to `t`. -/
def routed (q t : Nat) : Bool :=
  match X.B'.find? q with
  | some qb => qb.term.succs.any (X.split · t)
  | none => false

/-- `ψ`, a phi of the new block `P`, takes from each block `Q` of `g` that goes to `P` the operand the input's phi `φ` takes from `Q`. -/
def carries (P : Nat) (ψ φ : Phi) : Bool :=
  (X.predsL P).all fun Q => decide (Steps.inc ψ Q = Steps.inc φ Q)

/-- An output phi of the block `t` against the input's: the same value and type; an operand from a block of `f` is the input's from
    it, and that block does not go to `t` through a new block (its entry is replaced); an operand from a new block `P` is a phi `ψ` of
    `P` that carries the input's operand from each predecessor of `P`. -/
def phiOk (t : Nat) (φ' φ : Phi) : Bool :=
  φ'.dst == φ.dst && decide (φ'.ty = φ.ty) && φ'.incoming.all fun (o, q) =>
    if X.orig q then !X.routed q t && decide (Steps.inc φ q = some o)
    else match o, X.B'.find? q with
      | .var d, some nb => nb.phis.any fun ψ => ψ.dst == d && X.carries q ψ φ
      | _, _ => false

/-- The phis of the block `t`, one by one (`phiOk`). -/
def phisOk (t : Nat) : List Phi → List Phi → Bool
  | [], [] => true
  | p' :: ps', p :: ps => X.phiOk t p' p && phisOk t ps' ps
  | _, _ => false

/-- An output block: a block of `f` with the same statements, phis as `phiOk` allows and terminator slot by slot (`tgt`); or a new block
    `jump t` to a block of `f`, with at least one predecessor and phis of fresh and distinct names, each carrying the operands of a phi
    of `t`.  (That a new block has no statements is checked where a slot targets it: `split`.) -/
def blockOk (b' : HBlock) : Bool :=
  match X.B.find? b'.id with
  | some b => decide (b'.body = b.body) && X.phisOk b'.id b'.phis b.phis && H.termRelH X.tgt b'.term b.term
  | none => match b'.term with
    | .base (.jump t) =>
      !(X.predsL b'.id).isEmpty && decide (b'.phis.map (·.dst)).Nodup &&
        match X.B.find? t with
        | some tb => b'.phis.all fun ψ => !X.ids.contains ψ.dst && tb.phis.any (X.carries b'.id ψ)
        | none => false
    | _ => false

end Ctx

/-- The check: `g` is `f` with new blocks, each a `jump` to a block of `f` with phis, which `g`'s terminators route slots of `f` through,
    and the phis of the target taking the new block's phis in place of the routed entries (`Ctx.blockOk`: for each block of `g`). -/
def preheaderOk (f g : HFunc) : Bool :=
  let X := Ctx.of f g
  g.name == f.name && decide (g.params = f.params) &&
    (match f.blocks.head?, g.blocks.head? with
      | some e, some e' => e.id == e'.id
      | _, _ => false) &&
    g.blocks.all X.blockOk

/-! ## What the check says -/

/-- The context's blocks of `f` are `f`'s. -/
theorem Ctx.find_B (f g : HFunc) (id : Nat) : (Ctx.of f g).B.find? id = f.blocks.find? (·.id == id) := by
  simp only [Ctx.of, Steps.NatMap.find?_ofListBy]

/-- The context's blocks of `g` are `g`'s. -/
theorem Ctx.find_B' (f g : HFunc) (id : Nat) : (Ctx.of f g).B'.find? id = g.blocks.find? (·.id == id) := by
  simp only [Ctx.of, Steps.NatMap.find?_ofListBy]

/-- The blocks of `g` with a slot to `n`: the predecessors the check reads. -/
theorem Ctx.mem_predsL (f g : HFunc) (n q : Nat) :
    q ∈ (Ctx.of f g).predsL n ↔ ∃ b ∈ g.blocks, b.id = q ∧ n ∈ b.term.succs := by
  unfold Ctx.predsL
  simp only [Ctx.of, mem_predsOf, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, d, hd, rfl, rfl⟩
    exact ⟨b, hb, rfl, hd⟩
  · rintro ⟨b, hb, rfl, hd⟩
    exact ⟨b, hb, n, hd, rfl, rfl⟩

variable {X : Ctx}

/-- A new block the check accepts: a block of `g` that is not one of `f` and jumps to the block `t` of `f`, with no statements. -/
theorem Ctx.split_spec {n t : Nat} (h : X.split n t = true) :
    X.orig n = false ∧ X.orig t = true ∧ ∃ nb, X.B'.find? n = some nb ∧ nb.body = [] ∧ nb.term = .base (.jump t) := by
  unfold Ctx.split at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hn, ht⟩, hb⟩ := h
  refine ⟨hn, ht, ?_⟩
  rcases hf : X.B'.find? n with _ | nb
  · rw [hf] at hb; cases hb
  · rw [hf] at hb
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hb
    exact ⟨nb, rfl, hb.1, hb.2⟩

/-- An output block of `f`'s id that the check accepts. -/
theorem Ctx.blockOk_orig {b' b : HBlock} (h : X.blockOk b' = true) (hb : X.B.find? b'.id = some b) :
    b'.body = b.body ∧ X.phisOk b'.id b'.phis b.phis = true ∧ H.termRelH X.tgt b'.term b.term = true := by
  simp only [Ctx.blockOk, hb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- An output block the check accepts that `f` has no block of the id of: it jumps to a block `t` of `f`, its phis' names are distinct
    and not `f`'s, and each phi carries the operands of one phi of `t`. -/
theorem Ctx.blockOk_new {nb : HBlock} (h : X.blockOk nb = true) (hn : X.B.find? nb.id = none) :
    ∃ t tb, nb.term = .base (.jump t) ∧ (nb.phis.map (·.dst)).Nodup ∧ X.B.find? t = some tb ∧
      ∀ ψ ∈ nb.phis, ψ.dst ∉ X.ids ∧ ∃ φ ∈ tb.phis, X.carries nb.id ψ φ = true := by
  simp only [Ctx.blockOk, hn] at h
  split at h
  swap
  · cases h
  rename_i t ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨-, hnd⟩, h⟩ := h
  rcases htb : X.B.find? t with _ | tb
  · rw [htb] at h; cases h
  rw [htb] at h
  refine ⟨t, tb, ht, hnd, htb, fun ψ hψ => ?_⟩
  have := List.all_eq_true.mp h ψ hψ
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at this
  obtain ⟨h1, φ, hφ, h2⟩ := this
  exact ⟨by simpa using h1, φ, hφ, h2⟩

/-! ## Entering a block -/

/-- A phi's operand from a block, as the first entry from it. -/
theorem inc_some {φ : Phi} {q : Nat} {o : Operand} (h : Steps.inc φ q = some o) :
    (o, q) ∈ φ.incoming ∧ φ.incoming.find? (·.2 == q) = some (o, q) := by
  unfold Steps.inc at h
  obtain ⟨⟨o₁, q₁⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have hq : q₁ = q := by simpa using List.find?_some hf
  subst hq
  exact ⟨List.mem_of_find?_eq_some hf, hf⟩

/-- How the output's environment `e'` and block `p'` it entered the block from stand to the input's `e` and `p`: the same block of
    `f`; or the output came through the new block `P`, entered from the block `Q` of `g` the input was entered from, and `P`'s phis
    hold, for each `ψ`, the value of the operand the input's phi takes from `Q`. -/
def Prev (X : Ctx) (e' e : HEnv) (p' p : Option Nat) : Prop :=
  (p' = p ∧ ∀ x, p' = some x → X.orig x = true) ∨
  ∃ P Q nb, p' = some P ∧ p = some Q ∧ X.B'.find? P = some nb ∧ X.orig P = false ∧ Q ∈ X.predsL P ∧
    ∀ ψ ∈ nb.phis, ∃ o v, Steps.inc ψ Q = some o ∧ H.evalOp e o = some v ∧ e'[ψ.dst]? = some v

theorem phiVal_some (e : HEnv) (q : Nat) (φ : Phi) :
    phiVal e (some q) φ = (φ.incoming.find? (·.2 == q)).bind fun x => H.evalOp e x.1 := rfl

/-- A phi the check accepts takes, from where the output was entered from, the value the input's takes from where the input was. -/
theorem phiVal_ok {X : Ctx} {f : HFunc} {t : Nat} {φ' φ : Phi} (h : X.phiOk t φ' φ = true)
    (hin : ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∈ f.ids) {e' e : HEnv} (he : Ext f e' e) {p' p : Option Nat}
    (hp : Prev X e' e p' p) {v : H.Val} (hv : phiVal e' p' φ' = some v) : phiVal e p φ = some v := by
  rcases p' with _ | q'
  · simp [phiVal] at hv
  rcases hf : φ'.incoming.find? (·.2 == q') with _ | ⟨o', q₁⟩
  · simp [phiVal_some, hf] at hv
  have hq : q₁ = q' := by simpa using List.find?_some hf
  subst hq
  have hv' : H.evalOp e' o' = some v := by simpa [phiVal_some, hf] using hv
  have hm := List.mem_of_find?_eq_some hf
  simp only [Ctx.phiOk, Bool.and_eq_true, List.all_eq_true] at h
  have hl := h.2 _ hm
  simp only at hl
  by_cases ho : X.orig q₁ = true
  · simp only [ho, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨hmem, hfind⟩ := inc_some hl.2
    have hpp : p = some q₁ := by
      rcases hp with ⟨rfl, -⟩ | ⟨P, Q, nb, hP, -, -, hn, -⟩
      · rfl
      · obtain rfl := Option.some.inj hP
        rw [ho] at hn
        cases hn
    subst hpp
    rw [evalOp_ext he (hin _ hmem)] at hv'
    rw [phiVal_some, hfind]
    exact hv'
  · have ho' : X.orig q₁ = false := by simpa using ho
    simp only [ho', Bool.false_eq_true, ↓reduceIte] at hl
    rcases o' with d | ⟨_, _⟩
    swap
    · cases hl
    rcases hb' : X.B'.find? q₁ with _ | nb'
    · rw [hb'] at hl; cases hl
    rw [hb'] at hl
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨ψ, hψm, hψd, hcar⟩ := hl
    rcases hp with ⟨-, hx⟩ | ⟨P, Q, nb, hP, hpp, hnb, -, hQ, hψ⟩
    · exact absurd (hx q₁ rfl) ho
    obtain rfl := Option.some.inj hP
    subst hpp
    rw [hb'] at hnb
    obtain rfl := Option.some.inj hnb
    obtain ⟨o, v₀, hinc, hev, hbind⟩ := hψ ψ hψm
    have hφ : Steps.inc φ Q = some o := by
      have := of_decide_eq_true (List.all_eq_true.mp hcar Q hQ)
      rw [← this]
      exact hinc
    obtain ⟨-, hfind⟩ := inc_some hφ
    have hvv : v = v₀ := by
      have : e'[d]? = some v := hv'
      rw [← hψd, hbind] at this
      exact (Option.some.inj this).symm
    rw [phiVal_some, hfind, hvv]
    exact hev

theorem Ctx.phisOk_dsts {X : Ctx} {t : Nat} :
    ∀ {ps' ps : List Phi}, X.phisOk t ps' ps = true →
      ps'.map (fun φ => (φ.dst, φ.ty)) = ps.map (fun φ => (φ.dst, φ.ty))
  | [], [], _ => rfl
  | p' :: ps', p :: ps, h => by
    simp only [Ctx.phisOk, Ctx.phiOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [List.map_cons, h.1.1.1, h.1.1.2, Ctx.phisOk_dsts h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Ctx.phisOk] at h

/-- The phis of an accepted block take, from where the output was entered from, the values the input's take from where it was. -/
theorem phiVals_ok {X : Ctx} {f : HFunc} {t : Nat} {e' e : HEnv} (he : Ext f e' e) {p' p : Option Nat}
    (hp : Prev X e' e p' p) :
    ∀ {ps' ps : List Phi}, X.phisOk t ps' ps = true →
      (∀ φ ∈ ps, ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∈ f.ids) → ∀ {vs : List H.Val},
        phiVals e' p' ps' = some vs → phiVals e p ps = some vs
  | [], [], _, _, vs, h => h
  | p' :: ps', p :: ps, h, hin, vs, hv => by
    simp only [Ctx.phisOk, Bool.and_eq_true] at h
    obtain ⟨v, vs', hv₁, hv₂, rfl⟩ := mapM_cons_eq_some hv
    have h₁ := phiVal_ok h.1 (hin p (List.mem_cons_self ..)) he hp hv₁
    have h₂ := phiVals_ok he hp h.2 (fun φ hφ => hin φ (List.mem_cons_of_mem _ hφ)) hv₂
    simp only [phiVals, List.mapM_cons, h₁] at h₂ ⊢
    simp [h₂]
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp [Ctx.phisOk] at h

/-- Entering a block the check accepts, from where the output was, is entering the input's from where it was, in agreeing
    environments. -/
theorem enter_ok {X : Ctx} {f : HFunc} {structs : List (String × List Ty)} {t : Nat} {b' b : HBlock}
    (hphis : X.phisOk t b'.phis b.phis = true) (hin : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∈ f.ids)
    {e' e : HEnv} (he : Ext f e' e) {p' p : Option Nat} (hp : Prev X e' e p' p) {e₁' : HEnv}
    (h : H.enter structs e' p' b' = some e₁') : ∃ e₁, H.enter structs e p b = some e₁ ∧ Ext f e₁' e₁ := by
  rw [enter_phiVals] at h ⊢
  rcases hv : phiVals e' p' b'.phis with _ | vs
  · rw [hv] at h; cases h
  rw [hv] at h
  rw [phiVals_ok he hp hphis hin hv, ← Ctx.phisOk_dsts hphis]
  exact bindVals_ext he h

/-! ## Entering a new block -/

theorem foldl_notin (k : Nat) :
    ∀ (l : List ((Nat × Ty) × H.Val)) (e : HEnv), k ∉ l.map (·.1.1) →
      (l.foldl (fun env (q : (Nat × Ty) × H.Val) => match q with | (d, v) => env.insert d.1 v) e)[k]? = e[k]?
  | [], _, _ => rfl
  | (d, v) :: l, e, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : ¬ d.1 = k := fun hh => h.1 hh.symm
    rw [List.foldl_cons, foldl_notin k l _ h.2, insert_get]
    simp only [hne, ↓reduceIte]

/-- In a list of bindings of distinct names, the environment has each binding's value. -/
theorem foldl_get :
    ∀ (l : List ((Nat × Ty) × H.Val)) (e : HEnv), (l.map (·.1.1)).Nodup →
      ∀ p ∈ l, (l.foldl (fun env (q : (Nat × Ty) × H.Val) => match q with | (d, v) => env.insert d.1 v) e)[p.1.1]? =
        some p.2
  | [], _, _, p, hp => by simp at hp
  | (d, v) :: l, e, hnd, p, hp => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [foldl_notin _ l _ hnd.1, insert_get]
      simp only [↓reduceIte]
    · exact foldl_get l _ hnd.2 p hp

theorem mapM_mem {α β : Type} {F : α → Option β} :
    ∀ {l : List α} {vs : List β}, l.mapM F = some vs → ∀ a ∈ l, ∃ v, (a, v) ∈ l.zip vs ∧ F a = some v
  | [], _, _, a, ha => by simp at ha
  | b :: l, vs, h, a, ha => by
    obtain ⟨v, vs', hv, hr, rfl⟩ := mapM_cons_eq_some h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨v, by simp, hv⟩
    · obtain ⟨w, hw, hF⟩ := mapM_mem hr a ha
      exact ⟨w, by simp [hw], hF⟩

/-- Entering a new block from `Q`, with distinct fresh names, whose phis' operands from `Q` are names of `f`: the environment still agrees
    with the input's on the names of `f`, and each phi holds the value of its operand from `Q` in the input's environment. -/
theorem newEnter {f : HFunc} {structs : List (String × List Ty)} {nb : HBlock} {Q : Nat}
    (hnd : (nb.phis.map (·.dst)).Nodup) (hfresh : ∀ ψ ∈ nb.phis, ψ.dst ∉ f.ids)
    (hops : ∀ ψ ∈ nb.phis, ∀ o, Steps.inc ψ Q = some o → ∀ x ∈ o.ids, x ∈ f.ids)
    {e' e : HEnv} (he : Ext f e' e) {e₁' : HEnv} (h : H.enter structs e' (some Q) nb = some e₁') :
    Ext f e₁' e ∧ ∀ ψ ∈ nb.phis, ∃ o v, Steps.inc ψ Q = some o ∧ H.evalOp e o = some v ∧ e₁'[ψ.dst]? = some v := by
  rw [enter_phiVals] at h
  rcases hv : phiVals e' (some Q) nb.phis with _ | vs
  · rw [hv] at h; cases h
  rw [hv] at h
  simp only [Option.bind_some] at h
  refine ⟨bindVals_fresh he (fun d hd => ?_) h, fun ψ hψ => ?_⟩
  · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hd
    exact hfresh ψ hψ
  obtain ⟨v, hmem, hψv⟩ := mapM_mem hv ψ hψ
  rw [phiVal_some] at hψv
  rcases hf : ψ.incoming.find? (·.2 == Q) with _ | ⟨o, q₁⟩
  · rw [hf] at hψv; cases hψv
  rw [hf] at hψv
  have hq : q₁ = Q := by simpa using List.find?_some hf
  subst hq
  have hinc : Steps.inc ψ q₁ = some o := by simp [Steps.inc, hf]
  have hev : H.evalOp e' o = some v := hψv
  refine ⟨o, v, hinc, by rw [← evalOp_ext he (hops ψ hψ o hinc)]; exact hev, ?_⟩
  unfold H.bindVals at h
  split at h
  · next hc =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hmem' : ((ψ.dst, ψ.ty), v) ∈ (nb.phis.map fun φ => (φ.dst, φ.ty)).zip vs := by
      rw [List.zip_map_left]
      exact List.mem_map.mpr ⟨(ψ, v), hmem, rfl⟩
    refine foldl_get _ e' ?_ ((ψ.dst, ψ.ty), v) hmem'
    have : ((nb.phis.map fun φ => (φ.dst, φ.ty)).zip vs).map (·.1.1) = nb.phis.map (·.dst) := by
      have h1 := congrArg (List.map fun d : Nat × Ty => d.1)
        (List.map_fst_zip (l₁ := nb.phis.map fun φ => (φ.dst, φ.ty)) (l₂ := vs) hc.1.le)
      simpa only [List.map_map, Function.comp_def] using h1
    rw [this]
    exact hnd
  · cases h

/-! ## Soundness -/

theorem added_refl {α : Type} {P : α → Prop} : ∀ l : List α, Added P l l
  | [] => .nil
  | _ :: l => .keep (added_refl l)

theorem Ctx.orig_false {X : Ctx} {n : Nat} (h : X.orig n = false) : X.B.find? n = none := by
  simpa [Ctx.orig] using h

/-- An accepted pair of functions is a refinement of the input by the output, for every calls' relation and execution
    environment.  The output's environment has the bindings of the new blocks' phis the input's has not. -/
theorem preheaderSplit_sim {c : H.Ctx} {I : ExecutionEnv} {f g : HFunc} (h : preheaderOk f g = true) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) g f := by
  intro C C' hC ρ args' args st' st o' ha hs hrun
  obtain ⟨og, ⟨e₀', env, he₀', hp, hr⟩, hog⟩ :=
    FuncSim.refl (fundH c I) g C C' hC ρ args' args st' st o' ha hs hrun
  simp only [preheaderOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hparams⟩, hentry⟩, hblocks⟩ := h
  obtain ⟨X, hX⟩ : ∃ X, X = Ctx.of f g := ⟨_, rfl⟩
  rw [← hX] at hblocks
  have fB : ∀ id, X.B.find? id = hSyn.block? f id := fun id => by rw [hX]; exact Ctx.find_B f g id
  have fB' : ∀ id, X.B'.find? id = hSyn.block? g id := fun id => by rw [hX]; exact Ctx.find_B' f g id
  have fP : ∀ n q, q ∈ X.predsL n ↔ ∃ b ∈ g.blocks, b.id = q ∧ n ∈ b.term.succs := fun n q => by
    rw [hX]; exact Ctx.mem_predsL f g n q
  have hids : X.ids = f.ids := by rw [hX]; rfl
  -- the simulation: the output at a block of `f`, or at a new block, against the input
  let Q : (HLang c I).BState → (HLang c I).BState → Prop := fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ =>
    st' = st ∧ Ext f e' e ∧
      ((X.orig b' = true ∧ b = b' ∧ Prev X e' e p' p) ∨
       ∃ Qb, X.split b' b = true ∧ p' = some Qb ∧ p = some Qb ∧ Qb ∈ X.predsL b')
  have sim : Sim (HLang c I) C C g f Q (fun o' o => o' = o) := by
    rintro ⟨e', p', b', st₁'⟩ ⟨e, p, b, st₁⟩ n' ⟨hst, hext, hpos⟩ h₁
    simp only at hst
    subst hst
    rcases hpos with ⟨horig, rfl, hprev⟩ | ⟨Qb, hsplit, rfl, rfl, hQ⟩
    · -- a block of `f`: the same statements, the terminator slot by slot
      obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
      have hobid : ob.id = b := by
        have h1 : hSyn.bid ob = b := by simpa using List.find?_some hob
        exact h1
      obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp horig
      have hbb' : hSyn.block? f b = some bb := by rw [← fB]; exact hbb
      have hbbm : bb ∈ f.blocks := List.mem_of_find?_eq_some hbb'
      have hin := HFunc.blockIn hbbm
      obtain ⟨hbody, hphis, hterm⟩ := Ctx.blockOk_orig (hblocks ob (List.mem_of_find?_eq_some hob))
        (by rw [hobid]; exact hbb)
      rw [← enter_eq c I] at he₁'
      obtain ⟨e₁, he₁, hext₁⟩ := enter_ok hphis hin.phiOps hext hprev he₁'
      rw [enter_eq c I] at he₁
      have hb : hSyn.body ob = hSyn.body bb := hbody
      rcases hrest with ⟨x', hbody', rfl⟩ | ⟨e₂', st₂', r', hbody', ht', rfl⟩
      · rw [hb] at hbody'
        obtain ⟨o₂, hbody'', hrel⟩ := body_added (added_refl _) (fun s hs => hin.ops s hs) hext₁ hbody'
        cases o₂ with
        | cont _ _ => exact hrel.elim
        | halt x =>
          have : x' = x := hrel
          subst this
          exact .inr ⟨_, .done (.bodyHalt hbb' he₁ hbody''), rfl⟩
      · rw [hb] at hbody'
        obtain ⟨o₂, hbody'', hrel⟩ := body_added (added_refl _) (fun s hs => hin.ops s hs) hext₁ hbody'
        cases o₂ with
        | halt x => exact hrel.elim
        | cont e₂ st₂'' =>
          obtain ⟨hext₂, rfl⟩ := hrel
          have key := H.stepTerm_rel hterm I e₂' st₂'
          rw [stepTerm_ext hext₂ hin.term] at key
          change hTRes st₂' (H.stepTerm I e₂' st₂' ob.term) = some r' at ht'
          rcases hx : H.stepTerm I e₂' st₂' ob.term with d' | vs | o | why | _ <;> rw [hx] at key ht' <;>
            simp only [hTRes, reduceCtorEq, Option.some.injEq] at ht' <;> subst ht' <;>
            rcases hy : H.stepTerm I e₂ st₂' bb.term with d | vs₂ | o₂ | why₂ | _ <;> rw [hy] at key <;>
            simp only [H.TRes.Rel, reduceCtorEq, H.TRes.ret.injEq, H.TRes.halt.injEq] at key
          · have h₂ := OneBlock.goto hbb' he₁ hbody'' (show hTRes st₂' (H.stepTerm I e₂ st₂' bb.term) = _ by
              rw [hy]; rfl)
            refine .inr ⟨_, ⟨rfl, hext₂, ?_⟩, fun o ho => .next h₂ ho⟩
            simp only [Ctx.tgt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at key
            rcases key with ⟨rfl, ho⟩ | hs
            · exact .inl ⟨ho, rfl, .inl ⟨rfl, fun x hx => by cases hx; exact horig⟩⟩
            · exact .inr ⟨b, hs, rfl, rfl, (fP _ _).2 ⟨ob, List.mem_of_find?_eq_some hob, hobid,
                DefinedH.stepTerm_goto hx⟩⟩
          · subst key
            exact .inr ⟨_, .done (.ret hbb' he₁ hbody'' (show hTRes st₂' (H.stepTerm I e₂ st₂' bb.term) = _ by
              rw [hy]; rfl)), rfl⟩
          · subst key
            exact .inr ⟨_, .done (.halt hbb' he₁ hbody'' (show hTRes st₂' (H.stepTerm I e₂ st₂' bb.term) = _ by
              rw [hy]; rfl)), rfl⟩
    · -- a new block `b'` from `Qb`: the input, entering `b` from `Qb`, stays put
      obtain ⟨hno, hob, nb₀, hfind₀, hbo, hterm₀⟩ := Ctx.split_spec hsplit
      obtain ⟨nb, e₁', hnb, he₁', hrest⟩ := h₁.parts
      have hfind : X.B'.find? b' = some nb := by rw [fB']; exact hnb
      obtain rfl : nb = nb₀ := Option.some.inj (hfind.symm.trans hfind₀)
      have hnbid : nb.id = b' := by
        have h1 : hSyn.bid nb = b' := by simpa using List.find?_some hnb
        exact h1
      obtain ⟨t, tb, hterm, hnd, htb, hfr⟩ :=
        Ctx.blockOk_new (hblocks nb (List.mem_of_find?_eq_some hnb)) (by rw [hnbid]; exact Ctx.orig_false hno)
      obtain rfl : b = t := by
        rw [hterm₀] at hterm
        exact Term.jump.inj (HTerm.base.inj hterm)
      have htb' : hSyn.block? f b = some tb := by rw [← fB]; exact htb
      have htbm : tb ∈ f.blocks := List.mem_of_find?_eq_some htb'
      rw [← enter_eq c I] at he₁'
      obtain ⟨hext₁, hvals⟩ := newEnter hnd (fun ψ hψ => hids ▸ (hfr ψ hψ).1) (fun ψ hψ o hinc => by
        obtain ⟨-, φ, hφ, hcar⟩ := hfr ψ hψ
        rw [hnbid] at hcar
        have := of_decide_eq_true (List.all_eq_true.mp hcar Qb hQ)
        rw [this] at hinc
        exact (HFunc.blockIn htbm).phiOps φ hφ (o, Qb) (inc_some hinc).1) hext he₁'
      have hb : hSyn.body nb = [] := hbo
      rcases hrest with ⟨x', hbody', _⟩ | ⟨e₂', st₂', r', hbody', ht', rfl⟩
      · rw [hb] at hbody'
        cases hbody'
      · rw [hb] at hbody'
        cases hbody'
        have ht'' : hTRes st₁' (H.stepTerm I e₁' st₁' (HTerm.base (.jump b))) = some r' := by
          rw [← hterm₀]; exact ht'
        simp only [H.stepTerm, hTRes, Option.some.injEq] at ht''
        subst ht''
        refine .inr ⟨(e, some Qb, b, st₁'), ⟨rfl, hext₁, .inl ⟨hob, rfl, .inr ⟨b', Qb, nb, ?_, rfl, hfind, hno, hQ,
          fun ψ hψ => ?_⟩⟩⟩, fun o ho => ho⟩
        · rfl
        · exact hvals ψ hψ
  -- the entry
  obtain ⟨e₀, he₀, hid⟩ : ∃ e₀, (hSyn.blocks f).head? = some e₀ ∧ hSyn.bid e₀ = hSyn.bid e₀' := by
    rcases hf : f.blocks.head? with _ | e₀
    · rw [hf] at hentry
      simp only at hentry
      cases hentry
    · refine ⟨e₀, hf, ?_⟩
      have he₀'' : g.blocks.head? = some e₀' := he₀'
      rw [hf, he₀''] at hentry
      exact (beq_iff_eq.mp hentry)
  have horig : X.orig (hSyn.bid e₀') = true := by
    have : (hSyn.block? f (hSyn.bid e₀)).isSome = true :=
      List.find?_isSome.mpr ⟨e₀, List.mem_of_mem_head? he₀, by simp⟩
    rw [Ctx.orig, fB, ← hid]
    exact this
  obtain ⟨o, ho, hx⟩ := sim.run hr (env, none, hSyn.bid e₀, st)
    ⟨rfl, fun _ _ => rfl, .inl ⟨horig, hid, .inl ⟨rfl, fun _ h => by cases h⟩⟩⟩
  refine ⟨o, ⟨e₀, env, he₀, ?_, ?_⟩, ?_⟩
  · have hp' : H.bindVals c.structs {} g.params args = some env := hp
    rw [hparams] at hp'
    exact hp'
  · exact ho
  · rcases hx with hx | rfl
    · exact Rel.eqWith_ref.2 (.inl hx)
    · exact hog

end Fe.Sonatina.Cfg.PreheaderSplit
