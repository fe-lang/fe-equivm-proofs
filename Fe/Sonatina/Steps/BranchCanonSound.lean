import Fe.Sonatina.Steps.L2
import Fe.Sonatina.Steps.Validate

/-!
# `branch_canonicalize` and `branch_conditions`: the facts of the check

The output has the input's blocks; the simulation (`BR`, `SpillBranchCanon.lean`) relates the
output and the input at
the same block entered from the same block, the output's environment binding less (`EnvSub`)
and only output values (`DomSub`), the input carrying the definedness invariant and L2
(`BlockInv`, `BlockPure`).  In a block, an output statement steps with the same input statement,
and the input steps alone through a deleted `is_zero` (total on the words the definedness
invariant gives; its result is no output value).  A peeled branch reads, in the input, the value
of `is_zero^k c'`, which L2 unfolds at the branch to `c'`'s value (`peel_sound`).
-/

namespace Fe.Sonatina.Steps

open Ethereum Fe Fe.EVM

/-! ## What the check gives -/

/-- What a `branch_canonicalize` check accepting `f` to `f'` gives. -/
structure BCFacts (f f' : Func) : Prop where
  params : f'.params = f.params
  machine' : f'.machine = true
  valid : (domTree f).valid f = true
  ssa : ssa f (domTree f) = true
  len : f'.blocks.length = f.blocks.length
  blocks : ∀ p ∈ f'.blocks.zip f.blocks, (BCtx.of f f').blockOk p.1 p.2 = true

theorem checkBranchCanon_facts {f : Func} {ids : Option (List (List Nat))} {s : FuncSnap}
    (h : checkBranchCanon f ids s = true) : BCFacts f s.func := by
  unfold checkBranchCanon at h
  rcases ids with _ | ids
  · simp at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hp⟩, hm⟩, hv⟩, hs⟩, hl⟩, hb⟩, _⟩, _⟩ := h
  exact ⟨hp, hm, hv, hs, hl, hb⟩

theorem BCtx.blockOk_spec {X : BCtx} {b' b : Block} (h : X.blockOk b' b = true) :
    b'.id = b.id ∧ b'.phis = b.phis ∧ bodyOk X.OD b'.body b.body = true ∧
      X.termOk b'.term b.term = true := by
  unfold BCtx.blockOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Blocks paired in order with equal ids: a block of the first list by its id has its pair. -/
theorem find_zip {P : Block → Block → Prop} :
    ∀ {l' l : List Block}, l'.length = l.length → (∀ p ∈ l'.zip l, p.1.id = p.2.id ∧ P p.1 p.2) →
      ∀ {id : Nat} {b' : Block}, l'.find? (·.id == id) = some b' →
        ∃ b, l.find? (·.id == id) = some b ∧ P b' b
  | [], _, _, _, _, _, h => by cases h
  | _ :: _, [], hl, _, _, _, _ => by simp at hl
  | x' :: l', x :: l, hl, h, id, b', hf => by
    have hx := h (x', x) (List.mem_cons_self ..)
    rw [List.find?_cons] at hf ⊢
    rw [← hx.1]
    split at hf
    · next he =>
      simp only [he, Option.some.injEq] at hf ⊢
      subst hf
      exact ⟨x, rfl, hx.2⟩
    · next he =>
      simp only [he]
      exact find_zip (by simpa using hl) (fun p hp => h p (List.mem_cons_of_mem _ hp)) hf

theorem bc_block {f f' : Func} (F : BCFacts f f') {id : Nat} {b' : Block}
    (h : f'.block? id = some b') : ∃ b, f.block? id = some b ∧
      b'.id = b.id ∧ b'.phis = b.phis ∧ bodyOk (BCtx.of f f').OD b'.body b.body = true ∧
        (BCtx.of f f').termOk b'.term b.term = true :=
  find_zip (P := fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧
      bodyOk (BCtx.of f f').OD b'.body b.body = true ∧ (BCtx.of f f').termOk b'.term b.term = true)
    F.len (fun p hp => let h := BCtx.blockOk_spec (F.blocks p hp); ⟨h.1, h⟩) h

theorem bc_head {f f' : Func} (F : BCFacts f f') {e' : Block} (he' : f'.blocks.head? = some e') :
    ∃ e, f.blocks.head? = some e ∧ e'.id = e.id := by
  cases hf : f'.blocks with
  | nil => rw [hf] at he'; cases he'
  | cons x' l' =>
    rw [hf] at he'
    cases hg : f.blocks with
    | nil => have := F.len; rw [hf, hg] at this; simp at this
    | cons x l =>
      simp only [List.head?_cons, Option.some.injEq] at he'
      have := (BCtx.blockOk_spec (F.blocks (x', x) (by rw [hf, hg]; exact List.mem_cons_self ..))).1
      exact ⟨x, rfl, he' ▸ this⟩

/-! ## Peeling -/

section peel

variable {sig : Sigs} {syms : List String} {f f' : Func}

/-- A value read at point `(b, k)`: each statement definition of it comes before the point. -/
def UseAt (f : Func) (T : DomTree) (b k : Nat) : Operand → Prop
  | .var u => ∀ d j, (u, Def.stmt d j) ∈ defList f → Before T d j b k
  | _ => True

theorem isZeroArg_spec {f f' : Func} {c c₁ : Operand}
    (h : isZeroArg (BCtx.of f f').B (BCtx.of f f').D (BCtx.of f f').T c = some c₁) :
    ∃ u d j blk s ty, c = .var u ∧ (u, Def.stmt d j) ∈ defList f ∧
      ((domTree f).reach.find? d).isSome = true ∧ f.block? d = some blk ∧ blk.body[j]? = some s ∧
      s.inst = .isZero c₁ ∧ s.dsts = [(u, ty)] := by
  unfold isZeroArg at h
  split at h
  · next u =>
    split at h
    · next d j hD =>
      split at h
      · next hr =>
        split at h
        · next blk hblk =>
          split at h
          · next s hs =>
            split at h
            · next a u' ty hi hd =>
              split at h
              · next hu =>
                subst hu
                simp only [Option.some.injEq] at h
                subst h
                refine ⟨u', d, j, blk, s, ty, rfl, defsOf_mem hD, hr, ?_, hs, hi, hd⟩
                simpa [BCtx.of, NatMap.find?_ofListBy, Func.block?] using hblk
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- Before is transitive through a statement's dominance: an operand's definition before a
    statement before the point is before the point. -/
theorem before_trans {T : DomTree} {e d j d₁ j₁ b k : Nat} (hroot : T.idom.find? e = none)
    (hbroot : T.Anc e b) (h₁ : (d₁ = d ∧ j₁ < j) ∨ (d₁ ≠ d ∧ T.Anc d₁ d))
    (h : Before T d j b k) : Before T d₁ j₁ b k := by
  rcases h₁ with ⟨rfl, hj⟩ | ⟨hne, ha⟩
  · rcases h with h | ⟨rfl, hk⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, by omega⟩
  · rcases h with ⟨hne', ha'⟩ | ⟨rfl, _⟩
    · refine Or.inl ⟨fun he => ?_, ha.trans ha'⟩
      subst he
      exact hne' (DomTree.anc_antisymm hroot hbroot ha' ha)
    · exact Or.inl ⟨hne, ha⟩

/-- A peeled branch goes where the input's goes: `peelOk` and L2 at the branch. -/
theorem peel_sound (hwf : f.wf sig syms = true) (F : BCFacts f f') {X : Nat} {blk : Block}
    (hb : f.block? X = some blk) (hr : ((domTree f).reach.find? X).isSome = true) {kX : Nat}
    {env : Env} (hpu : PureInv f (domTree f) X kX env) {c' : Operand} {a' b' : Nat} :
    ∀ n c a b, peelOk (BCtx.of f f').B (BCtx.of f f').D (BCtx.of f f').T c' a' b' n c a b = true →
      UseAt f (domTree f) X kX c → ∀ v, intVal env c = some v →
        ∃ v', intVal env c' = some v' ∧
          (if v.2 != 0 then a else b) = (if v'.2 != 0 then a' else b')
  | 0, _, _, _, h, _, _, _ => by simp [peelOk] at h
  | n + 1, c, a, b, h, huse, v, hv => by
    have hU := UniqueDefs.of_ssa F.ssa
    have hmem := List.mem_of_find?_eq_some hb
    have hid : blk.id = X := by simpa using List.find?_some hb
    obtain ⟨e, he⟩ : ∃ e, f.blocks.head? = some e := by
      cases h : f.blocks.head? with
      | none => rw [List.head?_eq_none_iff] at h; rw [h] at hmem; cases hmem
      | some e => exact ⟨e, rfl⟩
    have hroot := (DomTree.valid_entry F.valid he).2
    have hbroot := hid ▸ DomTree.valid_root F.valid he hmem (hid ▸ hr)
    unfold peelOk at h
    split at h
    swap
    · cases h
    next c₁ hz =>
    obtain ⟨u, d, j, dblk, s, ty, rfl, hdef, hdr, hdb, hsj, hinst, hdsts⟩ := isZeroArg_spec hz
    have hdmem := List.mem_of_find?_eq_some hdb
    have hbef : Before (domTree f) d j X kX := huse d j hdef
    obtain ⟨vals, hpv, hl, hbound⟩ :=
      hpu d j dblk s hdb hsj (by rw [hinst]; rfl) hdr hbef
    rw [hinst] at hpv
    simp only [pureVals, Option.map_eq_some_iff] at hpv
    obtain ⟨⟨bits, x⟩, hx, rfl⟩ := hpv
    have hu := hbound ((u, ty), bool (x == 0)) (by rw [hdsts]; exact List.mem_singleton_self _)
    have hty : ty = .int 256 := ((Func.wf_words hwf).2 dblk hdmem).2 s (List.mem_of_getElem? hsj)
      (u, ty) (by rw [hdsts]; exact List.mem_singleton_self _)
    subst hty
    -- the input's condition is `is_zero c₁`
    have hvx : v = (256, if x = 0 then 1 else 0) := by
      have : intVal env (.var u) = some (256, (if x = 0 then 1 else 0) % 2 ^ 256) := by
        simp only [intVal, opVal]
        rw [hu]
        by_cases h0 : x = 0 <;> simp [bool, Val.as, Ty.bits, h0]
      rw [hv] at this
      cases x <;> simpa using this
    subst hvx
    have htgt : (if (if x = 0 then 1 else 0) != 0 then a else b) = (if x != 0 then b else a) := by
      by_cases h0 : x = 0 <;> simp [h0]
    rw [htgt]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | h
    · exact ⟨(bits, x), hx, rfl⟩
    · -- the next `is_zero`: its definition is before the branch
      have huse₁ : UseAt f (domTree f) X kX c₁ := by
        cases c₁ with
        | var w =>
          intro d₁ j₁ hdef₁
          refine before_trans hroot hbroot ?_ hbef
          have hop : Operand.var w ∈ s.inst.args := by rw [hinst]; exact List.mem_singleton_self _
          rcases stmt_operand hwf F.ssa hdb hdr hsj hop with hp | ⟨blk', hb', hph | ⟨j', hj', s', hs', hv'⟩⟩ |
            ⟨d', hne', ha', hdefd⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            cases hU.fn (param_def hq) hdef₁
          · rw [hdb] at hb'; cases hb'
            obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
            have hdid : dblk.id = d := by simpa using List.find?_some hdb
            cases hU.fn (hdid ▸ phi_def hdmem hφ) hdef₁
          · rw [hdb] at hb'; cases hb'
            obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv'
            have hdid : dblk.id = d := by simpa using List.find?_some hdb
            have := hU.fn (hdid ▸ stmt_def hdmem hs' hdd) hdef₁
            simp only [Def.stmt.injEq] at this
            obtain ⟨rfl, rfl⟩ := this
            exact Or.inl ⟨rfl, hj'⟩
          · rcases definedIn_def hdefd with h' | ⟨j'', h'⟩
            · cases hU.fn h' hdef₁
            · have := (Def.stmt.inj (hU.fn h' hdef₁)).1
              subst this
              exact Or.inr ⟨hne', ha'⟩
        | imm => trivial
      obtain ⟨v', hv', htg⟩ := peel_sound hwf F hb hr hpu n c₁ b a h huse₁ (bits, x) hx
      exact ⟨v', hv', htg⟩

end peel

/-! ## The simulation -/

section sim

variable {sig : Sigs} {syms : List String} {f f' : Func}

/-- The relation before statement `k` of block `b`. -/
def BMid (f f' : Func) (e' e : Env) (b k : Nat) : Prop :=
  EnvSub e' e ∧ DomSub f' e' ∧ PointInv f (domTree f) b k e ∧ PureInv f (domTree f) b k e ∧
    ((domTree f).reach.find? b).isSome = true

/-- The simulation: the same block entered from the same block. -/
def BR (f f' : Func) (s' s : BState) : Prop :=
  s'.2 = s.2 ∧ EnvSub s'.1 s.1 ∧ DomSub f' s'.1 ∧ BlockInv f (domTree f) s ∧
    BlockPure f (domTree f) s

theorem mapM_option_sub {α β : Type} {g' g : α → Option β} (hg : ∀ a v, g' a = some v → g a = some v) :
    ∀ {l : List α} {vs : List β}, l.mapM g' = some vs → l.mapM g = some vs
  | [], _, h => h
  | a :: l, vs, h => by
    rw [List.mapM_cons] at h ⊢
    rcases ha : g' a with _ | b
    · rw [ha] at h; simp at h
    rcases hl : l.mapM g' with _ | bs
    · rw [ha, hl] at h; simp at h
    rw [ha, hl] at h
    rw [hg a b ha, mapM_option_sub hg hl]
    exact h

/-- Entering the same block in an environment that binds less. -/
theorem enterOpt_sub {env' env : Env} (h : EnvSub env' env) {prev : Option Nat} {blk : Block}
    {e₁' : Env} (he : enterOpt env' prev blk = some e₁') :
    ∃ e₁, enterOpt env prev blk = some e₁ ∧ EnvSub e₁' e₁ ∧
      ∀ k, (e₁'[k]?).isSome = true → k ∈ blk.phis.map (·.dst) ∨ (env'[k]?).isSome = true := by
  unfold enterOpt at he ⊢
  rcases hv : blk.phis.mapM (fun phi => prev >>= inc phi >>= opVal env') with _ | vals
  · rw [hv] at he; cases he
  rw [hv] at he
  rw [mapM_option_sub (g' := fun phi => prev >>= inc phi >>= opVal env') (fun phi v hpv => by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hpv ⊢
    obtain ⟨o, ho, hov⟩ := hpv
    exact ⟨o, ho, h.opVal hov⟩) hv]
  simp only [Option.bind_eq_bind, Option.bind_some] at he ⊢
  split at he
  · next hl =>
    simp only [Option.some.injEq] at he
    subst he
    refine ⟨_, by rw [if_pos hl], EnvSub.fold h _, fun k hk => ?_⟩
    obtain ⟨v, hk'⟩ := Option.isSome_iff_exists.mp hk
    rcases fold_get_cases _ _ _ _ hk' with ⟨x, hx, rfl, _⟩ | ⟨he, _⟩
    · left
      rw [← enter_keys (by simpa using hl)]
      exact List.mem_map_of_mem hx
    · right; rw [he]; rfl
  · cases he

theorem out_stmt_def {ob : Block} (hob : ob ∈ f'.blocks) {s : Stmt} (hs : s ∈ ob.body) {x : Nat × Ty}
    (hx : x ∈ s.dsts) : ((defsOf f').find? x.1).isSome = true := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hs
  exact defsOf_isSome (stmt_def hob hj hx)

end sim

end Fe.Sonatina.Steps
