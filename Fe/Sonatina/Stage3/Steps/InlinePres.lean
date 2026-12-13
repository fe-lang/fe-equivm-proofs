import Fe.Sonatina.Stage3.Steps.InlineFull

/-!
# Preservation of `hPreWith` across `Inline` (`s4/inline`)

Proves that every `full` site with a continuation (`s.cont.isSome = true`) and every simple site
(`remove`, `splice`, `spliceTerm`) preserves `∃ T, hPreWith f.skel T = true`.  This lets
`Inline.site` keep the caller in `ok` instead of recomputing `hPre` after every site.
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open OptFacts (IdRun InlineSite InlineShape)

/-! ## Section 1: `distinct`, `predMap`, `Path`, and `DomTree` helpers -/

theorem distinctAux_of_nodup : ∀ (seen : Steps.NatMap Unit) (l : List Nat),
    l.Nodup → (∀ x ∈ l, seen.find? x = none) → Steps.distinctAux seen l = true
  | _, [], _, _ => rfl
  | seen, x :: xs, hnd, hseen => by
    rw [List.nodup_cons] at hnd
    simp only [Steps.distinctAux, Steps.NatMap.insertNew_spec]
    have hx : (seen.find? x).isNone = true := Option.isNone_iff_eq_none.mpr (hseen x (List.mem_cons_self ..))
    rw [hx]
    refine distinctAux_of_nodup _ xs hnd.2 fun y hy => ?_
    have hne : y ≠ x := fun he => hnd.1 (he ▸ hy)
    rw [Steps.NatMap.find?_insert, if_neg hne]
    exact hseen y (List.mem_cons_of_mem _ hy)

theorem distinct_of_nodup {l : List Nat} (h : l.Nodup) : Steps.distinct l = true :=
  distinctAux_of_nodup .empty l h fun x _ => by simp [Steps.NatMap.find?_empty]

theorem mem_foldl_predMap_succs (bid : Nat) : ∀ (ss : List Nat) (m : Steps.NatMap (List Nat)) (x p : Nat),
    p ∈ ((ss.foldl (fun m s => m.insert s (bid :: (m.find? s).getD [])) m).find? x).getD [] ↔
      (p = bid ∧ x ∈ ss) ∨ p ∈ (m.find? x).getD []
  | [], m, x, p => by simp
  | s :: ss, m, x, p => by
    rw [List.foldl_cons, mem_foldl_predMap_succs bid ss _ x p, Steps.NatMap.find?_insert]
    by_cases hs : s = x
    · subst hs
      simp only [↓reduceIte, Option.getD_some, List.mem_cons]
      tauto
    · simp only [if_neg (Ne.symm hs), List.mem_cons]
      constructor
      · rintro (⟨rfl, hx⟩ | hm)
        · exact .inl ⟨rfl, .inr hx⟩
        · exact .inr hm
      · rintro (⟨rfl, rfl | hx⟩ | hm)
        · exact absurd rfl hs
        · exact .inl ⟨rfl, hx⟩
        · exact .inr hm

theorem mem_predMap_foldl : ∀ (bs : List Block) (m : Steps.NatMap (List Nat)) (x p : Nat),
    p ∈ ((bs.foldl (fun m b => b.term.succs.foldl
        (fun m s => m.insert s (b.id :: (m.find? s).getD [])) m) m).find? x).getD [] ↔
      (∃ b ∈ bs, b.id = p ∧ x ∈ b.term.succs) ∨ p ∈ (m.find? x).getD []
  | [], m, x, p => by simp
  | b :: bs, m, x, p => by
    rw [List.foldl_cons, mem_predMap_foldl bs _ x p, mem_foldl_predMap_succs]
    constructor
    · rintro (⟨b', hb', rfl, hx⟩ | ⟨rfl, hx⟩ | hm)
      · exact .inl ⟨b', List.mem_cons_of_mem _ hb', rfl, hx⟩
      · exact .inl ⟨b, List.mem_cons_self .., rfl, hx⟩
      · exact .inr hm
    · rintro (⟨b', hb', rfl, hx⟩ | hm)
      · rcases List.mem_cons.mp hb' with rfl | hb'
        · exact .inr (.inl ⟨rfl, hx⟩)
        · exact .inl ⟨b', hb', rfl, hx⟩
      · exact .inr (.inr hm)

theorem mem_predMap_iff (F : Func) (x p : Nat) :
    p ∈ ((Steps.predMap F).find? x).getD [] ↔ ∃ b ∈ F.blocks, b.id = p ∧ x ∈ b.term.succs := by
  unfold Steps.predMap
  rw [mem_predMap_foldl]
  simp [Steps.NatMap.find?_empty]

theorem ofListBy_find?_isSome {α : Type} (key : α → Nat) (l : List α) (x : Nat) :
    ((Steps.NatMap.ofListBy key l).find? x).isSome = true ↔ ∃ a ∈ l, key a = x := by
  rw [Steps.NatMap.find?_ofListBy, List.find?_isSome]
  simp [beq_iff_eq]

theorem cfgOk_spec {F : Func} (h : F.cfgOk = true) :
    ∃ e, F.blocks.head? = some e ∧ e.phis = [] ∧ (F.blocks.map (·.id)).Nodup ∧
      ∀ b ∈ F.blocks,
        (∀ t ∈ b.term.succs, t ≠ e.id ∧ ∃ bt ∈ F.blocks, bt.id = t) ∧
        (∀ phi ∈ b.phis, (phi.incoming.map (·.2)).Nodup ∧
          ∀ p, p ∈ phi.incoming.map (·.2) ↔ ∃ bp ∈ F.blocks, bp.id = p ∧ b.id ∈ bp.term.succs) := by
  unfold Func.cfgOk at h
  cases he : F.blocks.head? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    dsimp only at h
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hephi, hnd⟩, hall⟩ := h
    refine ⟨e, rfl, hephi, Steps.distinct_nodup hnd, fun b hb => ?_⟩
    obtain ⟨hsucc, hphi⟩ := hall b hb
    refine ⟨fun t ht => ?_, fun phi hφ => ?_⟩
    · obtain ⟨hne, his⟩ := hsucc t ht
      exact ⟨hne, (ofListBy_find?_isSome (·.id) F.blocks t).mp his⟩
    · obtain ⟨⟨hndp, hins⟩, hps⟩ := hphi phi hφ
      refine ⟨Steps.distinct_nodup hndp, fun p => ?_⟩
      rw [← mem_predMap_iff F b.id p]
      constructor
      · intro hp
        exact List.contains_iff_mem.mp (hins p hp)
      · intro hp
        exact List.contains_iff_mem.mp (hps p hp)

theorem cfgOk_intro {F : Func} {e : Block} (he : F.blocks.head? = some e) (hephi : e.phis = [])
    (hnd : (F.blocks.map (·.id)).Nodup)
    (hsucc : ∀ b ∈ F.blocks, ∀ t ∈ b.term.succs, t ≠ e.id ∧ ∃ bt ∈ F.blocks, bt.id = t)
    (hphi : ∀ b ∈ F.blocks, ∀ phi ∈ b.phis, (phi.incoming.map (·.2)).Nodup ∧
      ∀ p, p ∈ phi.incoming.map (·.2) ↔ ∃ bp ∈ F.blocks, bp.id = p ∧ b.id ∈ bp.term.succs) :
    F.cfgOk = true := by
  unfold Func.cfgOk
  rw [he]
  dsimp only
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨hephi, distinct_of_nodup hnd⟩, fun b hb => ⟨fun t ht => ?_, fun phi hφ => ?_⟩⟩
  · obtain ⟨hne, hmem⟩ := hsucc b hb t ht
    exact ⟨hne, (ofListBy_find?_isSome (·.id) F.blocks t).mpr hmem⟩
  · obtain ⟨hndp, hiff⟩ := hphi b hb phi hφ
    refine ⟨⟨distinct_of_nodup hndp, fun p hp => List.contains_iff_mem.mpr ?_⟩,
      fun p hp => List.contains_iff_mem.mpr ?_⟩
    · exact (mem_predMap_iff F b.id p).mpr ((hiff p).mp hp)
    · exact (hiff p).mpr ((mem_predMap_iff F b.id p).mp hp)

theorem path_head {F : Func} {e x : Nat} {bs : List Nat} (hp : Steps.Path F e x bs) :
    ∃ rest, bs = x :: rest := by
  cases hp with
  | start => exact ⟨[], rfl⟩
  | edge _ _ => exact ⟨_, rfl⟩

theorem path_prefix {F : Func} {e x : Nat} {bs : List Nat} (hp : Steps.Path F e x bs) :
    ∀ {d}, d ∈ bs → ∃ bs', Steps.Path F e d bs' ∧ ∀ z ∈ bs', z ∈ bs := by
  induction hp with
  | start =>
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact ⟨[_], .start, fun _ h => h⟩
  | @edge p b bs hpath hedge ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨_ :: bs, .edge hpath hedge, fun _ h => h⟩
    · obtain ⟨bs', hp', hsub⟩ := ih hd
      exact ⟨bs', hp', fun z hz => List.mem_cons_of_mem _ (hsub z hz)⟩

theorem path_prefix_avoid {F : Func} {e x forbid : Nat} {bs : List Nat} (hp : Steps.Path F e x bs)
    (hav : ∀ z ∈ bs.tail, z ≠ forbid) :
    ∀ {d}, d ∈ bs → ∃ bs', Steps.Path F e d bs' ∧ ∀ z ∈ bs'.tail, z ≠ forbid := by
  induction hp with
  | start =>
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact ⟨[_], .start, fun _ h => nomatch h⟩
  | @edge p b bs hpath hedge ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨_ :: bs, .edge hpath hedge, hav⟩
    · have hav' : ∀ z ∈ bs.tail, z ≠ forbid := fun z hz => hav z (by
        obtain ⟨r, rfl⟩ := path_head hpath
        exact List.mem_cons_of_mem _ hz)
      exact ih hav' hd

theorem path_reach {F : Func} {T : Steps.DomTree} {e : Block} (hv : T.valid F = true)
    (he : F.blocks.head? = some e) {x : Nat} {bs : List Nat} (hp : Steps.Path F e.id x bs) :
    (T.reach.find? x).isSome = true := by
  induction hp with
  | start => exact (Steps.DomTree.valid_entry_core hv he).1
  | edge _ hedge ih => exact (Steps.DomTree.valid_edge_core hv ih hedge).1

theorem anc_ancAux_of_post {T : Steps.DomTree}
    (hstep : ∀ b p, T.idom.find? b = some p → ∃ kb kp, T.post.find? b = some kb ∧ T.post.find? p = some kp ∧ kb < kp)
    {d b : Nat} (hanc : T.Anc d b) :
    ∀ {kb kd : Nat}, T.post.find? b = some kb → T.post.find? d = some kd →
      ∀ fuel, kd - kb ≤ fuel → T.ancAux d fuel b = true := by
  induction hanc with
  | refl =>
    intro kb kd _ _ fuel _
    cases fuel <;> simp [Steps.DomTree.ancAux]
  | @step b p hp hanc ih =>
    intro kb kd hkb hkd fuel hle
    obtain ⟨kb', kp, hkb', hkp, hlt⟩ := hstep b p hp
    rw [hkb] at hkb'; cases hkb'
    have hlt2 : kb < kd := by
      clear ih hle fuel
      have go : ∀ {u v : Nat}, T.Anc v u → ∀ ku kv, T.post.find? u = some ku → T.post.find? v = some kv → ku ≤ kv := by
        intro u v ha
        induction ha with
        | refl => intro ku kv h1 h2; rw [h1] at h2; cases h2; exact Nat.le_refl _
        | step h1 _ ih' =>
          intro ku kv hku hkv
          obtain ⟨ku', kp', hku', hkp', hlt'⟩ := hstep _ _ h1
          rw [hku] at hku'; cases hku'
          have := ih' kp' kv hkp' hkv
          omega
      have := go hanc kp kd hkp hkd
      omega
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [Steps.DomTree.ancAux, hp, Bool.or_eq_true]
      exact .inr (ih hkp hkd fuel (by omega))

theorem ancAux_mono {T : Steps.DomTree} {d b : Nat} : ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
    T.ancAux d f₁ b = true → T.ancAux d f₂ b = true
  | 0, f₂, _, h => by
    simp only [Steps.DomTree.ancAux, beq_iff_eq] at h
    subst h
    cases f₂ <;> simp [Steps.DomTree.ancAux]
  | f₁ + 1, f₂, hle, h => by
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      simp only [Steps.DomTree.ancAux, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact .inl h
      · cases hp : T.idom.find? b with
        | none => rw [hp] at h; cases h
        | some p => simp only [hp] at h ⊢; exact .inr (ancAux_mono (by omega) h)

theorem lookup_of_nodup_map {α : Type} : ∀ {l : List (Nat × α)}, (l.map (·.1)).Nodup →
    ∀ {k a}, (k, a) ∈ l → l.lookup k = some a
  | [], _, _, _, h => nomatch h
  | (k', a') :: l, hnd, k, a, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup_cons]
    rcases List.mem_cons.mp h with he | h
    · cases he; simp
    · have hne : k ≠ k' := fun he => hnd.1 (he ▸ List.mem_map_of_mem (f := (·.1)) h)
      simp only [show (k == k') = false by simpa using hne]
      exact lookup_of_nodup_map hnd.2 h

theorem lookup_none_of_not_mem {α : Type} : ∀ {l : List (Nat × α)} {k : Nat},
    k ∉ l.map (·.1) → l.lookup k = none
  | [], _, _ => rfl
  | (k', a') :: l, k, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup_cons, show (k == k') = false by simpa using h.1]
    exact lookup_none_of_not_mem h.2

/-! ## Section 2: `runsSrcDisjoint` and `runPairs` -/

theorem mem_runPairs_iff {rs : List IdRun} {p z : Nat} :
    (p, z) ∈ runPairs rs ↔ ∃ r ∈ rs, r.src ≤ p ∧ p < r.src + r.len ∧ z = r.dst + (p - r.src) := by
  simp only [runPairs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, i, hi, rfl, rfl⟩
    exact ⟨r, hr, by omega, by omega, by omega⟩
  · rintro ⟨r, hr, h1, h2, rfl⟩
    exact ⟨r, hr, p - r.src, by omega, by omega, rfl⟩

theorem runsSrcDisjoint_nodup : ∀ {rs : List IdRun}, runsSrcDisjoint rs = true →
    ((runPairs rs).map (·.1)).Nodup
  | [], _ => List.nodup_nil
  | r :: rs, h => by
    simp only [runsSrcDisjoint, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    simp only [runPairs, List.flatMap_cons, List.map_append]
    rw [List.nodup_append]
    refine ⟨?_, runsSrcDisjoint_nodup h.2, ?_⟩
    · rw [List.map_map]
      have hfn : (Prod.fst ∘ fun i => (r.src + i, r.dst + i)) = fun i => r.src + i := rfl
      rw [hfn]
      exact List.Nodup.map (fun _ _ he => by omega) List.nodup_range
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := ha
      simp only [List.mem_map] at hb
      obtain ⟨⟨p, z⟩, hpz, rfl⟩ := hb
      obtain ⟨r', hr', h1, h2, -⟩ := mem_runPairs_iff.mp hpz
      have := h.1 r' hr'
      rcases this with (h0 | h0) | (hdis | hdis) <;> omega

theorem runMap_of_mem_runPairs : ∀ {rs : List IdRun}, runsSrcDisjoint rs = true →
    ∀ {p z}, (p, z) ∈ runPairs rs → runMap rs p = some z
  | [], _, _, _, h => by simp [runPairs] at h
  | r :: rs, h, p, z, hpz => by
    simp only [runsSrcDisjoint, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    simp only [runPairs, List.flatMap_cons, List.mem_append, List.mem_map, List.mem_range,
      Prod.mk.injEq] at hpz
    unfold runMap
    rw [List.findSome?_cons]
    rcases hpz with ⟨i, hi, rfl, rfl⟩ | hrest
    · simp [hi]
    · obtain ⟨r', hr', h1, h2, h3⟩ := mem_runPairs_iff.mp hrest
      have hnot : (decide (r.src ≤ p) && decide (p < r.src + r.len)) = false := by
        rcases h.1 r' hr' with (h0 | h0) | (hdis | hdis)
        · simp [h0]
        · omega
        · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      exact runMap_of_mem_runPairs h.2 hrest

theorem mem_runPairs_iff_runMap {rs : List IdRun} (hd : runsSrcDisjoint rs = true) {p z : Nat} :
    (p, z) ∈ runPairs rs ↔ runMap rs p = some z :=
  ⟨runMap_of_mem_runPairs hd, runPairs_of_runMap⟩

theorem inDst_of_runMap : ∀ {rs : List IdRun} {p z : Nat}, runMap rs p = some z → inDst rs z = true
  | [], _, _, h => by simp [runMap] at h
  | r :: rs, p, z, h => by
    unfold runMap at h
    rw [List.findSome?_cons] at h
    unfold inDst
    rw [List.any_cons, Bool.or_eq_true]
    by_cases hc : (decide (r.src ≤ p) && decide (p < r.src + r.len)) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      left
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      exact .inr (inDst_of_runMap h)

theorem runPairs_dst_nodup : ∀ {lo : Nat} {rs : List IdRun}, runsFresh lo rs = true →
    ((runPairs rs).map (·.2)).Nodup ∧ ∀ z ∈ (runPairs rs).map (·.2), lo ≤ z
  | _, [], _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | lo, r :: rs, h => by
    simp only [runsFresh, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hnd, hlo⟩ := runPairs_dst_nodup h.2
    simp only [runPairs, List.flatMap_cons, List.map_append]
    rw [List.nodup_append]
    refine ⟨⟨?_, hnd, ?_⟩, fun z hz => ?_⟩
    · rw [List.map_map]
      have hfn : (Prod.snd ∘ fun i => (r.src + i, r.dst + i)) = fun i => r.dst + i := rfl
      rw [hfn]
      exact List.Nodup.map (fun _ _ he => by omega) List.nodup_range
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := ha
      have := hlo _ hb
      omega
    · rcases List.mem_append.mp hz with hz | hz
      · simp only [List.mem_map, List.mem_range] at hz
        obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hz
        omega
      · have := hlo z hz; omega

/-! ## Section 3: `full` preserves `cfgOk` -/

theorem skel_succs (t : HTerm) : t.skel.succs = t.succs := by
  cases t with
  | base t => rfl
  | returnCode _ _ => rfl
  | revertWord _ _ => rfl
  | returnWord _ => rfl
  | revertBareWord _ => rfl

theorem mapOps_succs (σ : Operand → Operand) (t : HTerm) : (t.mapOps σ).succs = t.succs := by
  cases t with
  | base t =>
    cases t <;> simp [HTerm.mapOps, Term.mapOps, HTerm.succs, Term.succs, List.map_map, Function.comp_def]
  | returnCode _ _ => rfl
  | revertWord _ _ => rfl
  | returnWord _ => rfl
  | revertBareWord _ => rfl

theorem copyTerm_succs (σ : Operand → Operand) (β : Nat → Nat) (c : Nat) (t : HTerm) :
    (copyTerm σ β c t).succs = match t with
      | .base (.ret _) => [c]
      | _ => t.succs.map β := by
  cases t with
  | base t =>
    cases t with
    | brTable s d cs =>
      cases d <;> simp [copyTerm, HTerm.mapOps, Term.mapOps, HTerm.relabel, HTerm.succs, Term.succs,
        List.map_map, Function.comp_def]
    | _ =>
      simp [copyTerm, HTerm.mapOps, Term.mapOps, HTerm.relabel, HTerm.succs, Term.succs,
        List.map_map, Function.comp_def]
  | returnCode _ _ => rfl
  | revertWord _ _ => rfl
  | returnWord _ => rfl
  | revertBareWord _ => rfl

theorem Raw.OkW.mem_blocks_iff {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) {X : HBlock} :
    X ∈ (fraw f R).blocks ↔
      (∃ B ∈ f.blocks, B.id ≠ R.b.id ∧ X = R.fix B) ∨
      X = R.fix R.b' ∨ X ∈ R.copies ∨ X = R.C := by
  show X ∈ R.blocks f ↔ _
  unfold Raw.blocks
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨B, hB, hX⟩
    by_cases hBb : B.id = R.b.id
    · simp only [hBb, beq_self_eq_true, ↓reduceIte, List.cons_append, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hX
      rcases hX with rfl | hX | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl hX))
      · exact .inr (.inr (.inr rfl))
    · simp only [show (B.id == R.b.id) = false by simpa using hBb, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton] at hX
      exact .inl ⟨B, hB, hBb, hX⟩
  · rintro (⟨B, hB, hne, rfl⟩ | rfl | hcp | rfl)
    · exact ⟨B, hB, by simp [hne]⟩
    · exact ⟨R.b, hok.mem, by simp⟩
    · exact ⟨R.b, hok.mem, by simp [hcp]⟩
    · exact ⟨R.b, hok.mem, by simp⟩

theorem Raw.OkW.copies_ids {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) :
    R.copies.map (·.id) = (runPairs R.blks).map (·.2) := by
  let rec go : ∀ {ps : List (Nat × Nat)} {cps : List HBlock},
      List.Forall₂ (fun (p : Nat × Nat) (cp : HBlock) => ∃ blk, g.block? p.1 = some blk ∧
        copyOk g.params R.vals R.blks R.cont R.returns blk = true ∧
        cp = copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c p.2 blk) ps cps →
      cps.map (·.id) = ps.map (·.2)
    | [], [], .nil => rfl
    | _ :: _, _ :: _, .cons ⟨_, _, _, rfl⟩ hr => by
      simp [copyBlock, go hr]
  exact go hok.copies

theorem Raw.OkW.blocks_nodup {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) :
    ((fraw f R).blocks.map (·.id)).Nodup := by
  have hfnd : (f.blocks.map (·.id)).Nodup := by
    have := hPreWith_ids hok.hpf
    rw [skel_blocks, List.map_map] at this
    simpa [H.HBlock.skel, Function.comp_def] using this
  obtain ⟨hcpnd, hcplo⟩ := runPairs_dst_nodup hok.bfresh
  rw [← hok.copies_ids] at hcpnd hcplo
  have hcb : ∀ B ∈ f.blocks, B.id < nextBlock f := fun B hB => hok.lt_of_mem hB
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hok.mem
  have hmid : R.blocks f =
      l₁.map R.fix ++ (R.fix R.b' :: R.copies ++ [R.C]) ++ l₂.map R.fix := by
    unfold Raw.blocks
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    have hnot : ∀ l : List HBlock, (∀ B ∈ l, B.id ≠ R.b.id) →
        (l.flatMap fun B => if B.id == R.b.id then R.fix R.b' :: R.copies ++ [R.C] else [R.fix B]) =
        l.map R.fix := by
      intro l hl
      induction l with
      | nil => rfl
      | cons B rest ih =>
        rw [List.flatMap_cons, List.map_cons, if_neg (by simpa using hl B (List.mem_cons_self ..)),
          List.singleton_append, ih (fun X hX => hl X (List.mem_cons_of_mem _ hX))]
    rw [hsplit, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hfnd
    have hl₁ : ∀ B ∈ l₁, B.id ≠ R.b.id := fun B hB he =>
      hfnd.2.2 B.id (List.mem_map_of_mem hB) R.b.id (List.mem_cons_self ..) he
    have hl₂ : ∀ B ∈ l₂, B.id ≠ R.b.id := fun B hB he =>
      hfnd.2.1.1 (he ▸ List.mem_map_of_mem hB)
    simp only [hnot l₁ hl₁, hnot l₂ hl₂, beq_self_eq_true, ↓reduceIte, List.append_assoc]
  show ((R.blocks f).map (·.id)).Nodup
  rw [hmid]
  have hfixId : ∀ l : List HBlock, (l.map R.fix).map (·.id) = l.map (·.id) := fun l => by
    rw [List.map_map]; exact List.map_congr_left fun _ _ => rfl
  simp only [List.map_append, List.map_cons, List.map_nil, hfixId]
  simp only [Raw.fix, fixBlock, Raw.b', Raw.C]
  rw [hsplit, List.map_append, List.map_cons] at hfnd
  rw [List.nodup_append] at hfnd ⊢
  obtain ⟨h1, h2, h12⟩ := hfnd
  rw [List.nodup_cons] at h2
  have hlt1 : ∀ x ∈ l₁.map (·.id), x < nextBlock f := fun x hx => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
    exact hcb B (hsplit ▸ List.mem_append_left _ hB)
  have hlt2 : ∀ x ∈ l₂.map (·.id), x < nextBlock f := fun x hx => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
    exact hcb B (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hB))
  have hltb : R.b.id < nextBlock f := hcb R.b hok.mem
  have hcnot : R.c ∉ R.copies.map (·.id) := by
    rw [hok.copies_ids]
    intro hc
    obtain ⟨⟨p, z⟩, hpz, hzc⟩ := List.mem_map.mp hc
    obtain ⟨r, hr, h1', h2', hzr⟩ := mem_runPairs_iff.mp hpz
    have hin : inDst R.blks R.c = true := by
      refine List.any_eq_true.mpr ⟨r, hr, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      dsimp only at hzc
      omega
    rw [hok.cfresh.2] at hin; cases hin
  refine ⟨?_, h2.2, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h1, ?_, ?_⟩
    · rw [List.cons_append, List.nodup_cons, List.nodup_append]
      refine ⟨fun hm => ?_, hcpnd, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
      · rcases List.mem_append.mp hm with hm | hm
        · have := hcplo _ hm; omega
        · simp only [List.mem_singleton] at hm; have := hok.cfresh.1; omega
      · simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hcnot ha
    · intro a ha b hb hab
      subst hab
      have := hlt1 a ha
      rw [List.cons_append] at hb
      rcases List.mem_cons.mp hb with heq | hb
      · exact h12 a ha R.b.id (List.mem_cons_self ..) heq
      · rcases List.mem_append.mp hb with hb | hb
        · have := hcplo _ hb; omega
        · simp only [List.mem_singleton] at hb; have := hok.cfresh.1; omega
  · intro a ha b hb hab
    subst hab
    have := hlt2 a hb
    rcases List.mem_append.mp ha with ha | ha
    · exact h12 a ha a (List.mem_cons_of_mem _ hb) rfl
    · rw [List.cons_append] at ha
      rcases List.mem_cons.mp ha with heq | ha
      · rw [heq] at hb; exact h2.1 hb
      · rcases List.mem_append.mp ha with ha | ha
        · have := hcplo _ ha; omega
        · simp only [List.mem_singleton] at ha; have := hok.cfresh.1; omega

theorem Raw.OkW.mem_copies_iff {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) {cp : HBlock} :
    cp ∈ R.copies ↔ ∃ p z blk, (p, z) ∈ runPairs R.blks ∧ g.block? p = some blk ∧
      copyOk g.params R.vals R.blks R.cont R.returns blk = true ∧
      cp = copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c z blk := by
  let rec go : ∀ {ps : List (Nat × Nat)} {cps : List HBlock},
      List.Forall₂ (fun (p : Nat × Nat) (cp : HBlock) => ∃ blk, g.block? p.1 = some blk ∧
        copyOk g.params R.vals R.blks R.cont R.returns blk = true ∧
        cp = copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c p.2 blk) ps cps →
      (cp ∈ cps ↔ ∃ p z blk, (p, z) ∈ ps ∧ g.block? p = some blk ∧
        copyOk g.params R.vals R.blks R.cont R.returns blk = true ∧
        cp = copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c z blk)
    | [], [], .nil => by simp
    | p₀ :: ps, cp₀ :: cps, .cons ⟨blk₀, hgb₀, hcok₀, hcp₀⟩ hr => by
      subst hcp₀
      simp only [List.mem_cons, go hr]
      constructor
      · rintro (rfl | ⟨p, z, blk, hm, hgb, hcok, rfl⟩)
        · exact ⟨p₀.1, p₀.2, blk₀, .inl rfl, hgb₀, hcok₀, rfl⟩
        · exact ⟨p, z, blk, .inr hm, hgb, hcok, rfl⟩
      · rintro ⟨p, z, blk, hm, hgb, hcok, rfl⟩
        rcases hm with he | hm
        · cases p₀; cases he; rw [hgb₀] at hgb; cases hgb; exact .inl rfl
        · exact .inr ⟨p, z, blk, hm, hgb, hcok, rfl⟩
  exact go hok.copies

theorem full_cfgOk {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) (hbd : runsSrcDisjoint R.blks = true) (hrnd : R.returns.Nodup) :
    (fraw f R).skel.cfgOk = true := by
  obtain ⟨ef, hef, hefphi, hfnd, hfblk⟩ := cfgOk_spec (hPreWith_cfgOk hok.hpf)
  obtain ⟨eg, heg, hegphi, hgnd, hgblk⟩ := cfgOk_spec (hPreWith_cfgOk hok.hpg)
  rw [skel_blocks, List.head?_map] at hef heg
  obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp hef
  obtain ⟨eg₀, heg₀, rfl⟩ := Option.map_eq_some_iff.mp heg
  have he₀phi : e₀.phis = [] := by simpa [H.HBlock.skel] using hefphi
  have heg₀phi : eg₀.phis = [] := by simpa [H.HBlock.skel] using hegphi
  have hhead' : (fraw f R).blocks.head? = some (if e₀.id == R.b.id then R.fix R.b' else R.fix e₀) := by
    show (R.blocks f).head? = _
    rw [R.head_blocks f, he₀]; rfl
  let e' := if e₀.id == R.b.id then R.fix R.b' else R.fix e₀
  have he'id : e'.id = e₀.id := by
    dsimp [e']
    by_cases h : e₀.id = R.b.id
    · simp [h, Raw.fix, fixBlock, Raw.b']
    · simp [h, Raw.fix, fixBlock]
  have he'phi : e'.phis = [] := by
    dsimp [e']
    by_cases h : e₀.id = R.b.id
    · have hbm : e₀ ∈ f.blocks := List.mem_of_mem_head? he₀
      have hbe : e₀ = R.b := by
        have h1 := block_of_mem hok.hpf hbm
        have h2 := block_of_mem hok.hpf hok.mem
        rw [h] at h1; rw [h1] at h2; exact Option.some.inj h2
      subst hbe
      simp [Raw.fix, fixBlock, Raw.b', he₀phi]
    · simp [h, Raw.fix, fixBlock, he₀phi]
  have hnd' : ((fraw f R).skel.blocks.map (·.id)).Nodup := by
    rw [skel_blocks, List.map_map]
    simpa [H.HBlock.skel, Function.comp_def] using hok.blocks_nodup
  have hmem_skel : ∀ {X : Block}, X ∈ (fraw f R).skel.blocks ↔ ∃ H ∈ (fraw f R).blocks, H.skel = X := by
    intro X; simp [skel_blocks]
  have hcaller_ex : ∀ t, (∃ bt ∈ f.skel.blocks, bt.id = t) → ∃ bt ∈ (fraw f R).skel.blocks, bt.id = t := by
    intro t ⟨bt, hbt, hid⟩
    rw [skel_blocks, List.mem_map] at hbt
    obtain ⟨B, hB, rfl⟩ := hbt
    have hid' : B.id = t := hid
    by_cases hBb : B.id = R.b.id
    · exact ⟨(R.fix R.b').skel, hmem_skel.mpr ⟨_, hok.mem_blocks_iff.mpr (.inr (.inl rfl)), rfl⟩,
        by simp [H.HBlock.skel, Raw.fix, fixBlock, Raw.b', ← hBb, hid']⟩
    · exact ⟨(R.fix B).skel, hmem_skel.mpr ⟨_, hok.mem_blocks_iff.mpr (.inl ⟨B, hB, hBb, rfl⟩), rfl⟩,
        by simp [H.HBlock.skel, Raw.fix, fixBlock, hid']⟩
  have hcopy_ex : ∀ u, (runMap R.blks u).isSome = true →
      ∃ bt ∈ (fraw f R).skel.blocks, bt.id = nu R.blks u := by
    intro u hu
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hu
    obtain ⟨cp, hcp, blk, -, -, rfl⟩ := forall₂_left_mem hok.copies (runPairs_of_runMap hz)
    exact ⟨_, hmem_skel.mpr ⟨_, hok.mem_blocks_iff.mpr (.inr (.inr (.inl hcp))), rfl⟩,
      by simp [H.HBlock.skel, copyBlock, nu, hz]⟩
  have hcopy_id_ge : ∀ cp ∈ R.copies, nextBlock f ≤ cp.id := by
    intro cp hcp
    obtain ⟨p, z, blk, hpz, -, -, rfl⟩ := hok.mem_copies_iff.mp hcp
    have hrm := runMap_of_mem_runPairs hbd hpz
    have hlo := nu_lo hok.bfresh (x := p) (by simp [hrm])
    simpa [copyBlock, nu, hrm] using hlo
  have hcaller_lt : ∀ B ∈ f.blocks, B.id < nextBlock f := fun B hB => hok.lt_of_mem hB
  have he₀lt : e₀.id < nextBlock f := hcaller_lt e₀ (List.mem_of_mem_head? he₀)
  refine cfgOk_intro (e := e'.skel) (by rw [skel_blocks, List.head?_map, hhead']; rfl)
    (by simp [H.HBlock.skel, he'phi]) hnd' ?_ ?_
  · -- successors
    intro bk hbk t ht
    obtain ⟨X, hX, rfl⟩ := hmem_skel.mp hbk
    simp only [H.HBlock.skel, skel_succs] at ht ⊢
    rw [he'id]
    rcases hok.mem_blocks_iff.mp hX with ⟨B, hB, hne, rfl⟩ | rfl | hcp | rfl
    · simp only [Raw.fix, fixBlock, mapOps_succs] at ht
      obtain ⟨hneq, hex⟩ := (hfblk B.skel (List.mem_map_of_mem hB)).1 t (by simpa [H.HBlock.skel, skel_succs] using ht)
      exact ⟨hneq, hcaller_ex t hex⟩
    · simp only [Raw.fix, fixBlock, Raw.b', HTerm.mapOps, Term.mapOps, HTerm.succs, Term.succs,
        List.mem_singleton] at ht
      subst ht
      obtain ⟨eg', heg', hE⟩ := hok.entry
      have hEge : nextBlock f ≤ R.E := by
        have := nu_lo hok.bfresh (x := eg'.id) (by simp [hE])
        simpa [nu, hE] using this
      refine ⟨by omega, ?_⟩
      obtain ⟨bt, hbt, hid⟩ := hcopy_ex eg'.id (by simp [hE])
      exact ⟨bt, hbt, by simpa [nu, hE] using hid⟩
    · obtain ⟨p, z, blk, hpz, hgb, hcok, rfl⟩ := hok.mem_copies_iff.mp hcp
      simp only [copyBlock, copyTerm_succs] at ht
      split at ht
      · simp only [List.mem_singleton] at ht
        subst ht
        exact ⟨by have := hok.cfresh.1; omega,
          ⟨R.C.skel, hmem_skel.mpr ⟨_, hok.mem_blocks_iff.mpr (.inr (.inr (.inr rfl))), rfl⟩, rfl⟩⟩
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
        have hdm := (copyOk_spec hcok).2.2.2.1 d hd
        have hdge := nu_lo hok.bfresh hdm
        exact ⟨by omega, hcopy_ex d hdm⟩
    · simp only [Raw.C, mapOps_succs] at ht
      obtain ⟨hneq, hex⟩ := (hfblk R.b.skel (List.mem_map_of_mem hok.mem)).1 t
        (by simpa [H.HBlock.skel, skel_succs] using ht)
      exact ⟨hneq, hcaller_ex t hex⟩
  · -- phis
    intro bk hbk phi hφ
    obtain ⟨X, hX, rfl⟩ := hmem_skel.mp hbk
    simp only [H.HBlock.skel] at hφ ⊢
    -- Helper: characterize predecessors of any block id `x` in `(fraw f R).skel`
    rcases hok.mem_blocks_iff.mp hX with ⟨B, hB, hne, rfl⟩ | rfl | hcp | rfl
    · -- caller block `B ≠ R.b`
      simp only [Raw.fix, fixBlock] at hφ ⊢
      obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
      have hBlt := hcaller_lt B hB
      by_cases hsucc : B.id ∈ R.b.term.succs
      · have hcontB : R.b.term.succs.contains B.id = true := List.contains_iff_mem.mpr hsucc
        simp only [hcontB, ↓reduceIte, List.mem_map] at hφ₀
        obtain ⟨φ₁, hφ₁, rfl⟩ := hφ₀
        obtain ⟨hnd₁, hiff₁⟩ := (hfblk B.skel (List.mem_map_of_mem hB)).2 φ₁ hφ₁
        have hins_eq : ((mapPhi R.sub (retarget R.b.id R.c φ₁)).incoming.map (·.2)) =
            (φ₁.incoming.map (·.2)).map (fun q => if q == R.b.id then R.c else q) := by
          simp [mapPhi, retarget, List.map_map, Function.comp_def]
        rw [hins_eq]
        have hinj : ∀ a ∈ φ₁.incoming.map (·.2), ∀ b ∈ φ₁.incoming.map (·.2),
            (if a == R.b.id then R.c else a) = (if b == R.b.id then R.c else b) → a = b := by
          intro a ha b hb heq
          obtain ⟨ba, hba, rfl, -⟩ := (hiff₁ a).mp ha
          obtain ⟨bb, hbb, rfl, -⟩ := (hiff₁ b).mp hb
          rw [skel_blocks, List.mem_map] at hba hbb
          obtain ⟨Ba, hBa, rfl⟩ := hba; obtain ⟨Bb, hBb, rfl⟩ := hbb
          have ha_lt := hcaller_lt Ba hBa; have hb_lt := hcaller_lt Bb hBb
          have hc_ge := hok.cfresh.1
          simp only [H.HBlock.skel] at heq ⊢
          by_cases h1 : Ba.id = R.b.id
          · by_cases h2 : Bb.id = R.b.id
            · exact h1.trans h2.symm
            · simp [h1, h2] at heq; omega
          · by_cases h2 : Bb.id = R.b.id
            · simp [h1, h2] at heq; omega
            · simpa [h1, h2] using heq
        refine ⟨List.Nodup.map_on hinj hnd₁, fun p => ?_⟩
        constructor
        · intro hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          obtain ⟨bp, hbp, rfl, hbs⟩ := (hiff₁ q).mp hq
          rw [skel_blocks, List.mem_map] at hbp
          obtain ⟨Bp, hBp, rfl⟩ := hbp
          by_cases hqb : Bp.id = R.b.id
          · simp only [H.HBlock.skel, hqb, beq_self_eq_true, ↓reduceIte]
            exact ⟨R.C.skel, hmem_skel.mpr ⟨_, hok.mem_blocks_iff.mpr (.inr (.inr (.inr rfl))), rfl⟩,
              rfl, by simpa [H.HBlock.skel, Raw.C, skel_succs, mapOps_succs] using hsucc⟩
          · simp only [H.HBlock.skel, show (Bp.id == R.b.id) = false by simpa using hqb, Bool.false_eq_true, ↓reduceIte]
            exact ⟨(R.fix Bp).skel, hmem_skel.mpr ⟨_, hok.mem_blocks_iff.mpr (.inl ⟨Bp, hBp, hqb, rfl⟩), rfl⟩,
              rfl, by simpa [H.HBlock.skel, Raw.fix, fixBlock, skel_succs, mapOps_succs] using hbs⟩
        · rintro ⟨bp, hbp, rfl, hbs⟩
          obtain ⟨Bp, hBp, rfl⟩ := hmem_skel.mp hbp
          simp only [H.HBlock.skel, skel_succs] at hbs ⊢
          rcases hok.mem_blocks_iff.mp hBp with ⟨Bp₀, hBp₀, hne₀, rfl⟩ | rfl | hcp' | rfl
          · simp only [Raw.fix, fixBlock, mapOps_succs] at hbs ⊢
            have hq := (hiff₁ Bp₀.id).mpr ⟨Bp₀.skel, List.mem_map_of_mem hBp₀, rfl,
              by simpa [H.HBlock.skel, skel_succs] using hbs⟩
            exact List.mem_map.mpr ⟨Bp₀.id, hq, by simp [hne₀]⟩
          · simp only [Raw.fix, fixBlock, Raw.b', HTerm.mapOps, Term.mapOps, HTerm.succs, Term.succs,
              List.mem_singleton] at hbs
            obtain ⟨eg', -, hE⟩ := hok.entry
            have hEge : nextBlock f ≤ R.E := by
              have := nu_lo hok.bfresh (x := eg'.id) (by simp [hE])
              simpa [nu, hE] using this
            omega
          · obtain ⟨p', z', blk', hpz', -, hcok', rfl⟩ := hok.mem_copies_iff.mp hcp'
            simp only [copyBlock, copyTerm_succs] at hbs
            split at hbs
            · simp only [List.mem_singleton] at hbs; have := hok.cfresh.1; omega
            · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hbs
              have := nu_lo hok.bfresh ((copyOk_spec hcok').2.2.2.1 d hd); omega
          · simp only [Raw.C]
            have hq := (hiff₁ R.b.id).mpr ⟨R.b.skel, List.mem_map_of_mem hok.mem, rfl,
              by simpa [H.HBlock.skel, skel_succs] using hsucc⟩
            exact List.mem_map.mpr ⟨R.b.id, hq, by simp⟩
      · have hcontB : R.b.term.succs.contains B.id = false := by
          cases h : R.b.term.succs.contains B.id with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp h) hsucc
        simp only [hcontB, Bool.false_eq_true, ↓reduceIte] at hφ₀
        obtain ⟨hnd₁, hiff₁⟩ := (hfblk B.skel (List.mem_map_of_mem hB)).2 φ₀ hφ₀
        have hins_eq : (mapPhi R.sub φ₀).incoming.map (·.2) = φ₀.incoming.map (·.2) := by
          simp [mapPhi, List.map_map, Function.comp_def]
        rw [hins_eq]
        refine ⟨hnd₁, fun p => ?_⟩
        constructor
        · intro hp
          obtain ⟨bp, hbp, rfl, hbs⟩ := (hiff₁ p).mp hp
          rw [skel_blocks, List.mem_map] at hbp
          obtain ⟨Bp, hBp, rfl⟩ := hbp
          have hqb : Bp.id ≠ R.b.id := by
            intro he
            have hBe : Bp = R.b := by
              have h1 := block_of_mem hok.hpf hBp
              have h2 := block_of_mem hok.hpf hok.mem
              rw [he] at h1; rw [h1] at h2; exact Option.some.inj h2
            subst hBe
            exact hsucc (by simpa [H.HBlock.skel, skel_succs] using hbs)
          exact ⟨(R.fix Bp).skel, hmem_skel.mpr ⟨_, hok.mem_blocks_iff.mpr (.inl ⟨Bp, hBp, hqb, rfl⟩), rfl⟩,
            rfl, by simpa [H.HBlock.skel, Raw.fix, fixBlock, skel_succs, mapOps_succs] using hbs⟩
        · rintro ⟨bp, hbp, rfl, hbs⟩
          obtain ⟨Bp, hBp, rfl⟩ := hmem_skel.mp hbp
          simp only [H.HBlock.skel, skel_succs] at hbs ⊢
          rcases hok.mem_blocks_iff.mp hBp with ⟨Bp₀, hBp₀, -, rfl⟩ | rfl | hcp' | rfl
          · exact (hiff₁ Bp₀.id).mpr ⟨Bp₀.skel, List.mem_map_of_mem hBp₀, rfl,
              by simpa [H.HBlock.skel, Raw.fix, fixBlock, skel_succs, mapOps_succs] using hbs⟩
          · simp only [Raw.fix, fixBlock, Raw.b', HTerm.mapOps, Term.mapOps, HTerm.succs, Term.succs,
              List.mem_singleton] at hbs
            obtain ⟨eg', -, hE⟩ := hok.entry
            have hEge : nextBlock f ≤ R.E := by
              have := nu_lo hok.bfresh (x := eg'.id) (by simp [hE])
              simpa [nu, hE] using this
            omega
          · obtain ⟨p', z', blk', hpz', -, hcok', rfl⟩ := hok.mem_copies_iff.mp hcp'
            simp only [copyBlock, copyTerm_succs] at hbs
            split at hbs
            · simp only [List.mem_singleton] at hbs; have := hok.cfresh.1; omega
            · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hbs
              have := nu_lo hok.bfresh ((copyOk_spec hcok').2.2.2.1 d hd); omega
          · simp only [Raw.C, mapOps_succs] at hbs
            exact absurd hbs hsucc
    · -- `R.fix R.b'` (same proof as caller block `R.b`!)
      simp only [Raw.fix, fixBlock, Raw.b'] at hφ ⊢
      obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
      have hBlt := hcaller_lt R.b hok.mem
      by_cases hsucc : R.b.id ∈ R.b.term.succs
      · have hcontB : R.b.term.succs.contains R.b.id = true := List.contains_iff_mem.mpr hsucc
        simp only [hcontB, ↓reduceIte, List.mem_map] at hφ₀
        obtain ⟨φ₁, hφ₁, rfl⟩ := hφ₀
        obtain ⟨hnd₁, hiff₁⟩ := (hfblk R.b.skel (List.mem_map_of_mem hok.mem)).2 φ₁ hφ₁
        have hins_eq : ((mapPhi R.sub (retarget R.b.id R.c φ₁)).incoming.map (·.2)) =
            (φ₁.incoming.map (·.2)).map (fun q => if q == R.b.id then R.c else q) := by
          simp [mapPhi, retarget, List.map_map, Function.comp_def]
        rw [hins_eq]
        have hinj : ∀ a ∈ φ₁.incoming.map (·.2), ∀ b ∈ φ₁.incoming.map (·.2),
            (if a == R.b.id then R.c else a) = (if b == R.b.id then R.c else b) → a = b := by
          intro a ha b hb heq
          obtain ⟨ba, hba, rfl, -⟩ := (hiff₁ a).mp ha
          obtain ⟨bb, hbb, rfl, -⟩ := (hiff₁ b).mp hb
          rw [skel_blocks, List.mem_map] at hba hbb
          obtain ⟨Ba, hBa, rfl⟩ := hba; obtain ⟨Bb, hBb, rfl⟩ := hbb
          have ha_lt := hcaller_lt Ba hBa; have hb_lt := hcaller_lt Bb hBb
          have hc_ge := hok.cfresh.1
          simp only [H.HBlock.skel] at heq ⊢
          by_cases h1 : Ba.id = R.b.id
          · by_cases h2 : Bb.id = R.b.id
            · exact h1.trans h2.symm
            · simp [h1, h2] at heq; omega
          · by_cases h2 : Bb.id = R.b.id
            · simp [h1, h2] at heq; omega
            · simpa [h1, h2] using heq
        refine ⟨List.Nodup.map_on hinj hnd₁, fun p => ?_⟩
        constructor
        · intro hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          obtain ⟨bp, hbp, rfl, hbs⟩ := (hiff₁ q).mp hq
          rw [skel_blocks, List.mem_map] at hbp
          obtain ⟨Bp, hBp, rfl⟩ := hbp
          by_cases hqb : Bp.id = R.b.id
          · simp only [H.HBlock.skel, hqb, beq_self_eq_true, ↓reduceIte]
            exact ⟨R.C.skel, hmem_skel.mpr ⟨_, hok.mem_blocks_iff.mpr (.inr (.inr (.inr rfl))), rfl⟩,
              rfl, by simpa [H.HBlock.skel, Raw.C, skel_succs, mapOps_succs] using hsucc⟩
          · simp only [H.HBlock.skel, show (Bp.id == R.b.id) = false by simpa using hqb, Bool.false_eq_true, ↓reduceIte]
            exact ⟨(R.fix Bp).skel, hmem_skel.mpr ⟨_, hok.mem_blocks_iff.mpr (.inl ⟨Bp, hBp, hqb, rfl⟩), rfl⟩,
              rfl, by simpa [H.HBlock.skel, Raw.fix, fixBlock, skel_succs, mapOps_succs] using hbs⟩
        · rintro ⟨bp, hbp, rfl, hbs⟩
          obtain ⟨Bp, hBp, rfl⟩ := hmem_skel.mp hbp
          simp only [H.HBlock.skel, skel_succs] at hbs ⊢
          rcases hok.mem_blocks_iff.mp hBp with ⟨Bp₀, hBp₀, hne₀, rfl⟩ | rfl | hcp' | rfl
          · simp only [Raw.fix, fixBlock, mapOps_succs] at hbs ⊢
            have hq := (hiff₁ Bp₀.id).mpr ⟨Bp₀.skel, List.mem_map_of_mem hBp₀, rfl,
              by simpa [H.HBlock.skel, skel_succs] using hbs⟩
            exact List.mem_map.mpr ⟨Bp₀.id, hq, by simp [hne₀]⟩
          · simp only [Raw.fix, fixBlock, Raw.b', HTerm.mapOps, Term.mapOps, HTerm.succs, Term.succs,
              List.mem_singleton] at hbs
            obtain ⟨eg', -, hE⟩ := hok.entry
            have hEge : nextBlock f ≤ R.E := by
              have := nu_lo hok.bfresh (x := eg'.id) (by simp [hE])
              simpa [nu, hE] using this
            omega
          · obtain ⟨p', z', blk', hpz', -, hcok', rfl⟩ := hok.mem_copies_iff.mp hcp'
            simp only [copyBlock, copyTerm_succs] at hbs
            split at hbs
            · simp only [List.mem_singleton] at hbs; have := hok.cfresh.1; omega
            · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hbs
              have := nu_lo hok.bfresh ((copyOk_spec hcok').2.2.2.1 d hd); omega
          · simp only [Raw.C]
            have hq := (hiff₁ R.b.id).mpr ⟨R.b.skel, List.mem_map_of_mem hok.mem, rfl,
              by simpa [H.HBlock.skel, skel_succs] using hsucc⟩
            exact List.mem_map.mpr ⟨R.b.id, hq, by simp⟩
      · have hcontB : R.b.term.succs.contains R.b.id = false := by
          cases h : R.b.term.succs.contains R.b.id with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp h) hsucc
        simp only [hcontB, Bool.false_eq_true, ↓reduceIte] at hφ₀
        obtain ⟨hnd₁, hiff₁⟩ := (hfblk R.b.skel (List.mem_map_of_mem hok.mem)).2 φ₀ hφ₀
        have hins_eq : (mapPhi R.sub φ₀).incoming.map (·.2) = φ₀.incoming.map (·.2) := by
          simp [mapPhi, List.map_map, Function.comp_def]
        rw [hins_eq]
        refine ⟨hnd₁, fun p => ?_⟩
        constructor
        · intro hp
          obtain ⟨bp, hbp, rfl, hbs⟩ := (hiff₁ p).mp hp
          rw [skel_blocks, List.mem_map] at hbp
          obtain ⟨Bp, hBp, rfl⟩ := hbp
          have hqb : Bp.id ≠ R.b.id := by
            intro he
            have hBe : Bp = R.b := by
              have h1 := block_of_mem hok.hpf hBp
              have h2 := block_of_mem hok.hpf hok.mem
              rw [he] at h1; rw [h1] at h2; exact Option.some.inj h2
            subst hBe
            exact hsucc (by simpa [H.HBlock.skel, skel_succs] using hbs)
          exact ⟨(R.fix Bp).skel, hmem_skel.mpr ⟨_, hok.mem_blocks_iff.mpr (.inl ⟨Bp, hBp, hqb, rfl⟩), rfl⟩,
            rfl, by simpa [H.HBlock.skel, Raw.fix, fixBlock, skel_succs, mapOps_succs] using hbs⟩
        · rintro ⟨bp, hbp, rfl, hbs⟩
          obtain ⟨Bp, hBp, rfl⟩ := hmem_skel.mp hbp
          simp only [H.HBlock.skel, skel_succs] at hbs ⊢
          rcases hok.mem_blocks_iff.mp hBp with ⟨Bp₀, hBp₀, -, rfl⟩ | rfl | hcp' | rfl
          · exact (hiff₁ Bp₀.id).mpr ⟨Bp₀.skel, List.mem_map_of_mem hBp₀, rfl,
              by simpa [H.HBlock.skel, Raw.fix, fixBlock, skel_succs, mapOps_succs] using hbs⟩
          · simp only [Raw.fix, fixBlock, Raw.b', HTerm.mapOps, Term.mapOps, HTerm.succs, Term.succs,
              List.mem_singleton] at hbs
            obtain ⟨eg', -, hE⟩ := hok.entry
            have hEge : nextBlock f ≤ R.E := by
              have := nu_lo hok.bfresh (x := eg'.id) (by simp [hE])
              simpa [nu, hE] using this
            omega
          · obtain ⟨p', z', blk', hpz', -, hcok', rfl⟩ := hok.mem_copies_iff.mp hcp'
            simp only [copyBlock, copyTerm_succs] at hbs
            split at hbs
            · simp only [List.mem_singleton] at hbs; have := hok.cfresh.1; omega
            · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hbs
              have := nu_lo hok.bfresh ((copyOk_spec hcok').2.2.2.1 d hd); omega
          · simp only [Raw.C, mapOps_succs] at hbs
            exact absurd hbs hsucc
    · -- copied block `cp`
      obtain ⟨p₀, z₀, blk, hpz₀, hgb₀, hcok₀, rfl⟩ := hok.mem_copies_iff.mp hcp
      have hrm₀ : runMap R.blks p₀ = some z₀ := runMap_of_mem_runPairs hbd hpz₀
      have hnu₀ : nu R.blks p₀ = z₀ := by simp [nu, hrm₀]
      have hblkid : blk.id = p₀ := by simpa using List.find?_some hgb₀
      have hblkm : blk ∈ g.blocks := List.mem_of_find?_eq_some hgb₀
      simp only [copyBlock] at hφ ⊢
      obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
      have hne_eg : p₀ ≠ eg₀.id := by
        intro he
        have : blk = eg₀ := by
          have h1 := block_of_mem hok.hpg (List.mem_of_mem_head? heg₀)
          rw [← he] at h1
          have h2 : g.block? p₀ = some eg₀ := h1
          rw [hgb₀] at h2; exact Option.some.inj h2
        subst this; rw [heg₀phi] at hφ₀; cases hφ₀
      obtain ⟨hnd₁, hiff₁⟩ := (hgblk blk.skel (List.mem_map_of_mem hblkm)).2 φ₀ hφ₀
      have hincm : ∀ q ∈ φ₀.incoming, (runMap R.blks q.2).isSome = true :=
        fun q hq => ((copyOk_spec hcok₀).1 φ₀ hφ₀).2 q hq |>.2
      have hins_eq : (copyPhi (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) φ₀).incoming.map (·.2) =
          (φ₀.incoming.map (·.2)).map (nu R.blks) := by
        simp [copyPhi, List.map_map, Function.comp_def]
      rw [hins_eq]
      have hinj : ∀ a ∈ φ₀.incoming.map (·.2), ∀ b ∈ φ₀.incoming.map (·.2),
          nu R.blks a = nu R.blks b → a = b := by
        intro a ha b hb heq
        obtain ⟨qa, hqa, rfl⟩ := List.mem_map.mp ha
        obtain ⟨qb, hqb, rfl⟩ := List.mem_map.mp hb
        exact nu_inj hok.bfresh (hincm qa hqa) (hincm qb hqb) heq
      refine ⟨List.Nodup.map_on hinj hnd₁, fun p => ?_⟩
      constructor
      · intro hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨qq, hqq, rfl⟩ := List.mem_map.mp hq
        have hqm : (runMap R.blks qq.2).isSome = true := hincm qq hqq
        obtain ⟨zq, hzq⟩ := Option.isSome_iff_exists.mp hqm
        obtain ⟨cpq, hcpq, blkq, hgbq, hcokq, rfl⟩ := forall₂_left_mem hok.copies (runPairs_of_runMap hzq)
        obtain ⟨bq, hbq, hbqid, hbqsucc⟩ := (hiff₁ qq.2).mp hq
        rw [skel_blocks, List.mem_map] at hbq
        obtain ⟨Bq, hBq, rfl⟩ := hbq
        have hBqe : Bq = blkq := by
          have h1 := block_of_mem hok.hpg hBq
          have hbqid' : Bq.id = qq.2 := hbqid
          rw [hbqid'] at h1
          have h2 : g.block? qq.2 = some Bq := h1
          rw [hgbq] at h2; exact Option.some.inj h2.symm
        subst hBqe
        have hnotret : ∀ os, Bq.term ≠ .base (.ret os) := by
          intro os hos
          simp [H.HBlock.skel, hos, HTerm.skel, Term.succs] at hbqsucc
        refine ⟨_, hmem_skel.mpr ⟨_, hok.mem_blocks_iff.mpr (.inr (.inr (.inl hcpq))), rfl⟩,
          by simp [H.HBlock.skel, copyBlock, nu, hzq], ?_⟩
        simp only [H.HBlock.skel, copyBlock, skel_succs, copyTerm_succs]
        cases hterm : Bq.term with
        | base t =>
          cases t with
          | ret os => exact absurd hterm (hnotret os)
          | _ =>
            exact List.mem_map.mpr ⟨p₀, by rw [← hblkid, ← hterm]; simpa [H.HBlock.skel, skel_succs] using hbqsucc, hnu₀⟩
        | _ =>
          exact List.mem_map.mpr ⟨p₀, by rw [← hblkid, ← hterm]; simpa [H.HBlock.skel, skel_succs] using hbqsucc, hnu₀⟩
      · rintro ⟨bp, hbp, rfl, hbs⟩
        obtain ⟨Bp, hBp, rfl⟩ := hmem_skel.mp hbp
        simp only [H.HBlock.skel, skel_succs] at hbs ⊢
        have hzge : nextBlock f ≤ z₀ := hcopy_id_ge _ hcp
        rcases hok.mem_blocks_iff.mp hBp with ⟨Bp₀, hBp₀, -, rfl⟩ | rfl | hcp' | rfl
        · simp only [Raw.fix, fixBlock, mapOps_succs] at hbs
          have := lt_nextBlock (succ_mem_blockLabels hBp₀ hbs); omega
        · simp only [Raw.fix, fixBlock, Raw.b', HTerm.mapOps, Term.mapOps, HTerm.succs, Term.succs,
            List.mem_singleton] at hbs
          obtain ⟨eg', heg', hE⟩ := hok.entry
          rw [heg₀] at heg'; cases heg'
          have hnu_eq : nu R.blks eg₀.id = nu R.blks p₀ := by rw [hnu₀, hbs]; simp [nu, hE]
          exact absurd (nu_inj hok.bfresh (by simp [hE]) (by simp [hrm₀]) hnu_eq).symm hne_eg
        · obtain ⟨p', z', blk', hpz', hgb', hcok', rfl⟩ := hok.mem_copies_iff.mp hcp'
          simp only [copyBlock, copyTerm_succs] at hbs ⊢
          split at hbs
          · simp only [List.mem_singleton] at hbs
            have hin : inDst R.blks z₀ = true := inDst_of_runMap hrm₀
            rw [hbs, hok.cfresh.2] at hin; cases hin
          · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hbs
            have hdm := (copyOk_spec hcok').2.2.2.1 d hd
            have hdp : d = p₀ := nu_inj hok.bfresh hdm (by simp [hrm₀]) (hde.trans hnu₀.symm)
            subst hdp
            have hrm' := runMap_of_mem_runPairs hbd hpz'
            have hblkid' : blk'.id = p' := by simpa using List.find?_some hgb'
            have hblkm' : blk' ∈ g.blocks := List.mem_of_find?_eq_some hgb'
            have hq := (hiff₁ p').mpr ⟨blk'.skel, List.mem_map_of_mem hblkm', hblkid',
              by simp only [H.HBlock.skel, skel_succs]; rw [hblkid]; exact hd⟩
            exact List.mem_map.mpr ⟨p', hq, by simp [nu, hrm']⟩
        · simp only [Raw.C, mapOps_succs] at hbs
          have := lt_nextBlock (succ_mem_blockLabels hok.mem hbs); omega
    · -- continuation `R.C`
      simp only [Raw.C] at hφ ⊢
      rcases hok.cont with ⟨-, -, -, hcp⟩ | ⟨-, hco⟩
      · rw [hcp] at hφ; cases hφ
      rcases hco.shape with ⟨_, _, _, _, hcp, -, -, -, -⟩ | ⟨ps, rets, -, -, -, hrets, hcp⟩
      · rw [hcp] at hφ; cases hφ
      rw [hcp, List.mem_reverse, List.mem_map] at hφ
      obtain ⟨⟨⟨d, pv⟩, i⟩, -, rfl⟩ := hφ
      have hmap_rets : rets.map (·.1) = R.returns := by
        let rec go : ∀ {l₁ : List Nat} {l₂ : List (Nat × List Operand)},
            List.Forall₂ (fun Rt (q : Nat × List Operand) => q.1 = Rt ∧ ∃ blk, g.block? Rt = some blk ∧
              blk.term = .base (.ret q.2) ∧ q.2.length = R.rs.length) l₁ l₂ →
            l₂.map (·.1) = l₁
          | [], [], .nil => rfl
          | _ :: _, _ :: _, .cons h1 hr => by simp [h1.1, go hr]
        exact go hrets
      have hins_eq : (rets.map fun (Rt, os) => (sigma g.params R.args R.vals (os.getD i (.imm 0 0)),
          nu R.blks Rt)).map (·.2) = R.returns.map (nu R.blks) := by
        rw [List.map_map, ← hmap_rets, List.map_map]; rfl
      simp only [hins_eq]
      have hinj : ∀ a ∈ R.returns, ∀ b ∈ R.returns, nu R.blks a = nu R.blks b → a = b :=
        fun a ha b hb heq => nu_inj hok.bfresh (hco.mapped a ha) (hco.mapped b hb) heq
      refine ⟨List.Nodup.map_on hinj hrnd, fun p => ?_⟩
      constructor
      · intro hp
        obtain ⟨Rt, hRt, rfl⟩ := List.mem_map.mp hp
        obtain ⟨q, -, hq1, blk, hgb, hterm, -⟩ := forall₂_left_mem hrets hRt
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hco.mapped Rt hRt)
        obtain ⟨cp, hcp', blk', hgb', hcok', rfl⟩ := forall₂_left_mem hok.copies (runPairs_of_runMap hz)
        rw [hgb] at hgb'; cases hgb'
        exact ⟨_, hmem_skel.mpr ⟨_, hok.mem_blocks_iff.mpr (.inr (.inr (.inl hcp'))), rfl⟩,
          by simp [H.HBlock.skel, copyBlock, nu, hz],
          by simp [H.HBlock.skel, copyBlock, skel_succs, copyTerm_succs, hterm]⟩
      · rintro ⟨bp, hbp, rfl, hbs⟩
        obtain ⟨Bp, hBp, rfl⟩ := hmem_skel.mp hbp
        simp only [H.HBlock.skel, skel_succs] at hbs ⊢
        have hcge := hok.cfresh.1
        rcases hok.mem_blocks_iff.mp hBp with ⟨Bp₀, hBp₀, -, rfl⟩ | rfl | hcp' | rfl
        · simp only [Raw.fix, fixBlock, mapOps_succs] at hbs
          have := lt_nextBlock (succ_mem_blockLabels hBp₀ hbs); omega
        · simp only [Raw.fix, fixBlock, Raw.b', HTerm.mapOps, Term.mapOps, HTerm.succs, Term.succs,
            List.mem_singleton] at hbs
          obtain ⟨eg', -, hE⟩ := hok.entry
          have hin : inDst R.blks R.E = true := inDst_of_runMap hE
          rw [← hbs, hok.cfresh.2] at hin; cases hin
        · obtain ⟨p', z', blk', hpz', hgb', hcok', rfl⟩ := hok.mem_copies_iff.mp hcp'
          simp only [copyBlock, copyTerm_succs] at hbs ⊢
          split at hbs
          · next os hos =>
            have hblkid' : blk'.id = p' := by simpa using List.find?_some hgb'
            have hRt : p' ∈ R.returns := hblkid' ▸ ((copyOk_spec hcok').2.2.2.2 os hos).2
            have hrm' := runMap_of_mem_runPairs hbd hpz'
            exact List.mem_map.mpr ⟨p', hRt, by simp [nu, hrm']⟩
          · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hbs
            obtain ⟨zd, hzd⟩ := Option.isSome_iff_exists.mp ((copyOk_spec hcok').2.2.2.1 d hd)
            have hin : inDst R.blks (nu R.blks d) = true := by simp [nu, hzd, inDst_of_runMap hzd]
            rw [hde, hok.cfresh.2] at hin; cases hin
        · simp only [Raw.C, mapOps_succs] at hbs
          have := lt_nextBlock (succ_mem_blockLabels hok.mem hbs); omega

/-! ## Section 4: `full` preserves unique definitions and characterizes `defsOf` -/

theorem blockDefs_eq (b : HBlock) :
    (b.skel.phis.map (fun phi => (phi.dst, Steps.Def.phi b.skel.id)) ++
      b.skel.body.zipIdx.flatMap fun sk => sk.1.dsts.map fun d => (d.1, Steps.Def.stmt b.skel.id sk.2)).map (·.1) =
    (blockDecls b).map (·.1) := by
  simp only [H.HBlock.skel, blockDecls, List.map_append, List.map_map, Function.comp_def, List.map_flatMap]
  congr 1
  let rec go : ∀ (l : List HStmt) (n : Nat),
      ((l.map fun s => (⟨s.dsts, s.inst.skel⟩ : Stmt)).zipIdx n).flatMap
        (fun sk => sk.1.dsts.map (·.1)) = l.flatMap fun s => s.dsts.map (·.1)
    | [], _ => rfl
    | s :: l, n => by simp [List.zipIdx_cons, go l (n + 1)]
  exact go b.body 0

theorem defList_map_fst (f : HFunc) :
    (Steps.defList f.skel).map (·.1) = f.decls.map (·.1) := by
  simp only [Steps.defList, HFunc.skel, decls_eq, List.map_append, List.map_map, List.map_flatMap,
    Function.comp_def]
  congr 1
  rw [List.flatMap_map]
  exact List.flatMap_congr fun b _ => by
    have h := blockDefs_eq b
    simpa [H.HBlock.skel, List.map_append, List.map_map, List.map_flatMap, Function.comp_def] using h

theorem copyBlock_decls (σ : Operand → Operand) (ν β : Nat → Nat) (c B' : Nat) (blk : HBlock) :
    (blockDecls (copyBlock σ ν β c B' blk)).map (·.1) = ((blockDecls blk).map (·.1)).map ν := by
  simp only [blockDecls, copyBlock, copyPhi, copyStmt, List.map_append, List.map_map,
    List.map_flatMap, List.flatMap_map, Function.comp_def]

theorem Raw.OkW.defList_nodup {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) (hbd : runsSrcDisjoint R.blks = true)
    (hcnd : ∀ φ ∈ R.cphis, inDst R.vals φ.dst = false) :
    ((Steps.defList (fraw f R).skel).map (·.1)).Nodup := by
  rw [defList_map_fst]
  have hfnd := hPre_decls_nodup hok.hpf
  have hgnd := hPre_decls_nodup hok.hpg
  have hfids_lt : ∀ d ∈ f.decls, d.1 < nextVal f := fun d hd => by
    rw [decls_eq, List.mem_append] at hd
    rcases hd with hp | hb
    · exact lt_nextVal (HFunc.param_mem hp)
    · obtain ⟨B, hB, hBd⟩ := List.mem_flatMap.mp hb
      have hin := HFunc.blockIn hB
      rcases List.mem_append.mp hBd with hph | hst
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
        exact lt_nextVal (hin.phiDst φ hφ)
      · obtain ⟨s, hs, hdd⟩ := List.mem_flatMap.mp hst
        exact lt_nextVal (hin.dsts s hs d hdd)
  -- Split `f.blocks` around `R.b`
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hok.mem
  have hfn_ids : (f.blocks.map (·.id)).Nodup := by
    have := hPreWith_ids hok.hpf
    rw [skel_blocks, List.map_map] at this
    simpa [H.HBlock.skel, Function.comp_def] using this
  rw [hsplit, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hfn_ids
  have hl₁ : ∀ B ∈ l₁, B.id ≠ R.b.id := fun B hB he =>
    hfn_ids.2.2 B.id (List.mem_map_of_mem hB) R.b.id (List.mem_cons_self ..) he
  have hl₂ : ∀ B ∈ l₂, B.id ≠ R.b.id := fun B hB he =>
    hfn_ids.2.1.1 (he ▸ List.mem_map_of_mem hB)
  have hmid : (fraw f R).blocks =
      l₁.map R.fix ++ (R.fix R.b' :: R.copies ++ [R.C]) ++ l₂.map R.fix := by
    show R.blocks f = _
    unfold Raw.blocks
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    have hnot : ∀ l : List HBlock, (∀ B ∈ l, B.id ≠ R.b.id) →
        (l.flatMap fun B => if B.id == R.b.id then R.fix R.b' :: R.copies ++ [R.C] else [R.fix B]) =
        l.map R.fix := by
      intro l hl
      induction l with
      | nil => rfl
      | cons B rest ih =>
        rw [List.flatMap_cons, List.map_cons, if_neg (by simpa using hl B (List.mem_cons_self ..)),
          List.singleton_append, ih (fun X hX => hl X (List.mem_cons_of_mem _ hX))]
    simp only [hnot l₁ hl₁, hnot l₂ hl₂, beq_self_eq_true, ↓reduceIte, List.append_assoc]
  -- `fix` does not change `blockDecls`'s fst list
  have hfixDecls : ∀ B : HBlock, (blockDecls (R.fix B)).map (·.1) = (blockDecls B).map (·.1) := by
    intro B
    simp only [blockDecls, Raw.fix, fixBlock, List.map_append, List.map_map, List.map_flatMap, Function.comp_def]
    congr 1
    · split
      · simp [List.map_map, Function.comp_def, mapPhi, retarget]
      · simp [List.map_map, Function.comp_def, mapPhi]
    · rw [List.flatMap_map]
      exact List.flatMap_congr fun s _ => by cases s; rfl
  -- Caller defs (params + l₁ + b.phis + pre + post + l₂) are Nodup and all `< nextVal f`
  have hcaller_nd : (f.params.map (·.1) ++ l₁.flatMap (fun B => (blockDecls B).map (·.1)) ++
      R.b.phis.map (·.dst) ++ R.pre.flatMap (fun s => s.dsts.map (·.1)) ++
      R.post.flatMap (fun s => s.dsts.map (·.1)) ++ l₂.flatMap (fun B => (blockDecls B).map (·.1))).Nodup := by
    rw [decls_eq, hsplit] at hfnd
    simp only [List.flatMap_append, List.flatMap_cons, blockDecls, hok.body, List.map_append,
      List.map_flatMap, List.map_map, Function.comp_def, List.append_assoc] at hfnd ⊢
    -- Sublist of `hfnd` (dropping `R.rs.map (·.1)`)
    have hsub : List.Sublist
        (f.params.map (·.1) ++ (l₁.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))) ++
          (R.b.phis.map (·.dst) ++ (R.pre.flatMap (fun s => s.dsts.map (·.1)) ++
            (R.post.flatMap (fun s => s.dsts.map (·.1)) ++
              l₂.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))))))))
        (f.params.map (·.1) ++ (l₁.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))) ++
          (R.b.phis.map (·.dst) ++ (R.pre.flatMap (fun s => s.dsts.map (·.1)) ++
            (R.rs.map (·.1) ++ (R.post.flatMap (fun s => s.dsts.map (·.1)) ++
              l₂.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))))))))) := by
      refine List.Sublist.append_left (List.Sublist.append_left (List.Sublist.append_left
        (List.Sublist.append_left ?_ _) _) _) _
      exact List.sublist_append_right _ _
    exact hfnd.sublist hsub
  have hcaller_lt : ∀ x ∈ f.params.map (·.1) ++ l₁.flatMap (fun B => (blockDecls B).map (·.1)) ++
      R.b.phis.map (·.dst) ++ R.pre.flatMap (fun s => s.dsts.map (·.1)) ++
      R.post.flatMap (fun s => s.dsts.map (·.1)) ++ l₂.flatMap (fun B => (blockDecls B).map (·.1)),
      x < nextVal f := by
    intro x hx
    have hmem : x ∈ f.decls.map (·.1) := by
      rw [decls_eq, hsplit]
      simp only [List.flatMap_append, List.flatMap_cons, blockDecls, hok.body, List.map_append,
        List.map_flatMap, List.map_map, Function.comp_def, List.mem_append] at hx ⊢
      rcases hx with (((((h | h) | h) | h) | h) | h) <;> simp [h]
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem
    exact hfids_lt d hd
  -- Copied blocks' defs are Nodup, `≥ nextVal f`, and `inDst R.vals = true`
  have hcopies_props : (R.copies.flatMap (fun cp => (blockDecls cp).map (·.1))).Nodup ∧
      ∀ x ∈ R.copies.flatMap (fun cp => (blockDecls cp).map (·.1)),
        nextVal f ≤ x ∧ inDst R.vals x = true := by
    -- Each copy comes from a distinct block of `g` (by `runsSrcDisjoint`)
    have hpnd : ((runPairs R.blks).map (·.1)).Nodup := runsSrcDisjoint_nodup hbd
    have hgo : ∀ {ps : List (Nat × Nat)} {cps : List HBlock},
        (ps.map (·.1)).Nodup →
        List.Forall₂ (fun (p : Nat × Nat) (cp : HBlock) => ∃ blk, g.block? p.1 = some blk ∧
          copyOk g.params R.vals R.blks R.cont R.returns blk = true ∧
          cp = copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c p.2 blk) ps cps →
        (cps.flatMap (fun cp => (blockDecls cp).map (·.1))).Nodup ∧
        (∀ x ∈ cps.flatMap (fun cp => (blockDecls cp).map (·.1)),
          ∃ p ∈ ps.map (·.1), ∃ blk, g.block? p = some blk ∧
            ∃ d ∈ (blockDecls blk).map (·.1), (runMap R.vals d).isSome = true ∧ x = nu R.vals d) := by
      intro ps cps hpnd hfa
      induction hfa with
      | nil => exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
      | @cons p₀ cp₀ ps cps h1 hr ih =>
        rw [List.map_cons, List.nodup_cons] at hpnd
        obtain ⟨blk₀, hgb₀, hcok₀, rfl⟩ := h1
        obtain ⟨hih_nd, hih_mem⟩ := ih hpnd.2
        have hblk₀_nd : ((blockDecls blk₀).map (·.1)).Nodup := by
          have hm₀ := List.mem_of_find?_eq_some hgb₀
          obtain ⟨a₁, a₂, hsp⟩ := List.append_of_mem hm₀
          rw [decls_eq, hsp] at hgnd
          simp only [List.flatMap_append, List.flatMap_cons, List.map_append, List.map_flatMap] at hgnd
          exact ((List.nodup_append.mp ((List.nodup_append.mp hgnd).2.1)).2.1 |> List.nodup_append.mp).1
        have hblk₀_mapped : ∀ d ∈ (blockDecls blk₀).map (·.1), (runMap R.vals d).isSome = true := by
          intro d hd
          obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hd
          rcases List.mem_append.mp hdd with hph | hst
          · obtain ⟨φ, hφ, he⟩ := List.mem_map.mp hph
            have h1' : dd.1 = φ.dst := by cases he; rfl
            rw [h1']; exact defOk_mapped ((copyOk_spec hcok₀).1 φ hφ).1
          · obtain ⟨s, hs, hdd'⟩ := List.mem_flatMap.mp hst
            exact defOk_mapped (((copyOk_spec hcok₀).2.1 s hs).1 dd hdd')
        rw [List.flatMap_cons, copyBlock_decls, List.nodup_append]
        refine ⟨⟨?_, hih_nd, ?_⟩, fun x hx => ?_⟩
        · exact List.Nodup.map_on (fun a ha b hb he =>
            nu_inj hok.vfresh (hblk₀_mapped a ha) (hblk₀_mapped b hb) he) hblk₀_nd
        · intro a ha b hb hab
          subst hab
          obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp ha
          obtain ⟨p₁, hp₁, blk₁, hgb₁, d₁, hd₁, hm₁, heq⟩ := hih_mem _ hb
          have hd_eq : d₀ = d₁ := nu_inj hok.vfresh (hblk₀_mapped d₀ hd₀) hm₁ heq
          subst hd_eq
          have hne_p : p₀.1 ≠ p₁ := fun he => hpnd.1 (he ▸ hp₁)
          have hne_blk : blk₀ ≠ blk₁ := by
            intro he; subst he
            have h1' : blk₀.id = p₀.1 := by simpa using List.find?_some hgb₀
            have h2' : blk₀.id = p₁ := by simpa using List.find?_some hgb₁
            exact hne_p (h1'.symm.trans h2')
          -- `d₀` cannot be in two distinct blocks of `g` by `hgnd`!
          have hmem₀ := List.mem_of_find?_eq_some hgb₀
          have hmem₁ := List.mem_of_find?_eq_some hgb₁
          rw [decls_eq, List.map_append] at hgnd
          have hbg_nd := (List.nodup_append.mp hgnd).2.1
          rw [List.map_flatMap] at hbg_nd
          -- split `g.blocks` around `blk₀`
          obtain ⟨a₁, a₂, hsp⟩ := List.append_of_mem hmem₀
          rw [hsp, List.flatMap_append, List.flatMap_cons] at hbg_nd
          have hmem₁' : blk₁ ∈ a₁ ∨ blk₁ ∈ a₂ := by
            rw [hsp] at hmem₁
            rcases List.mem_append.mp hmem₁ with h | h
            · exact .inl h
            · rcases List.mem_cons.mp h with rfl | h
              · exact absurd rfl hne_blk
              · exact .inr h
          rcases hmem₁' with h1' | h2'
          · exact (List.nodup_append.mp hbg_nd).2.2 d₀
              (List.mem_flatMap.mpr ⟨blk₁, h1', hd₁⟩) d₀ (List.mem_append_left _ hd₀) rfl
          · exact (List.nodup_append.mp (List.nodup_append.mp hbg_nd).2.1).2.2 d₀ hd₀ d₀
              (List.mem_flatMap.mpr ⟨blk₁, h2', hd₁⟩) rfl
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
            exact ⟨p₀.1, List.mem_cons_self .., blk₀, hgb₀, d, hd, hblk₀_mapped d hd, rfl⟩
          · obtain ⟨p₁, hp₁, blk₁, hgb₁, d₁, hd₁, hm₁, rfl⟩ := hih_mem x hx
            exact ⟨p₁, List.mem_cons_of_mem _ hp₁, blk₁, hgb₁, d₁, hd₁, hm₁, rfl⟩
    obtain ⟨hnd, hmem⟩ := hgo hpnd hok.copies
    refine ⟨hnd, fun x hx => ?_⟩
    obtain ⟨_, -, _, -, d, -, hm, rfl⟩ := hmem x hx
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hm
    exact ⟨nu_lo hok.vfresh hm, by simp [nu, hz, inDst_of_runMap hz]⟩
  -- `R.cphis` dsts are Nodup, `≥ nextVal f`, and `inDst R.vals = false`
  have hcphis_props : (R.cphis.map (·.dst)).Nodup ∧
      ∀ x ∈ R.cphis.map (·.dst), nextVal f ≤ x ∧ inDst R.vals x = false := by
    rcases hok.cont with ⟨-, -, -, hcp⟩ | ⟨-, hco⟩
    · simp [hcp]
    rcases hco.shape with ⟨_, _, _, _, hcp, -, -, -, -⟩ | ⟨ps, rets, hres, hpsnd, hpsF, hrets, hcp⟩
    · simp [hcp]
    have hpl : ps.length = R.rs.length := by rw [← hco.len, hres, List.length_map]
    have hzi : ∀ {α : Type} (l : List α) (n : Nat), (l.zipIdx n).map Prod.fst = l := by
      intro α l; induction l with
      | nil => intro _; rfl
      | cons a l ih => intro n; simp [List.zipIdx_cons, ih]
    have hdsts : R.cphis.map (·.dst) = ps.reverse := by
      rw [hcp, List.map_reverse, List.map_map]
      congr 1
      refine (List.map_congr_left (g := fun x : ((Nat × Ty) × Nat) × Nat => x.1.2) (fun _ _ => rfl)).trans ?_
      rw [show (fun x : ((Nat × Ty) × Nat) × Nat => x.1.2) = (fun y : (Nat × Ty) × Nat => y.2) ∘ Prod.fst from rfl,
        ← List.map_map, hzi, List.map_snd_zip (by omega)]
    refine ⟨by rw [hdsts]; exact List.nodup_reverse.mpr hpsnd, fun x hx => ?_⟩
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
    have hxp : φ.dst ∈ ps := by
      have := List.mem_map_of_mem (f := (·.dst)) hφ
      rw [hdsts, List.mem_reverse] at this; exact this
    exact ⟨hpsF φ.dst hxp, hcnd φ hφ⟩
  -- Assemble all three disjoint pieces!
  -- First, note `(fraw f R).decls.map (·.1)` is a permutation of `caller ++ copies ++ cphis`
  have hperm : ((fraw f R).decls.map (·.1)).Perm
      ((f.params.map (·.1) ++ l₁.flatMap (fun B => (blockDecls B).map (·.1)) ++
        R.b.phis.map (·.dst) ++ R.pre.flatMap (fun s => s.dsts.map (·.1)) ++
        R.post.flatMap (fun s => s.dsts.map (·.1)) ++ l₂.flatMap (fun B => (blockDecls B).map (·.1))) ++
      R.copies.flatMap (fun cp => (blockDecls cp).map (·.1)) ++ R.cphis.map (·.dst)) := by
    rw [decls_eq, hmid]
    simp only [fraw, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.map_flatMap, List.flatMap_map, hfixDecls, List.append_assoc]
    have hb' : (blockDecls R.b').map (·.1) =
        R.b.phis.map (·.dst) ++ R.pre.flatMap (fun s => s.dsts.map (·.1)) := by
      simp [blockDecls, Raw.b', List.map_append, List.map_map, List.map_flatMap, Function.comp_def]
    have hC' : (blockDecls R.C).map (·.1) =
        R.cphis.map (·.dst) ++ R.post.flatMap (fun s => s.dsts.map (·.1)) := by
      simp only [blockDecls, Raw.C, List.map_append, List.map_map, List.map_flatMap, Function.comp_def]
      congr 1
      rw [List.flatMap_map]
      exact List.flatMap_congr fun s _ => by cases s; rfl
    rw [hb', hC']
    simp only [List.append_assoc]
    refine List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _
      (List.Perm.append_left _ ?_)))
    -- Goal: copies ++ (cphis ++ (post ++ l₂)) ~ post ++ (l₂ ++ (copies ++ cphis))
    have hrot : ∀ (A B C : List Nat), (A ++ (B ++ C)).Perm (C ++ (A ++ B)) := fun A B C => by
      rw [← List.append_assoc]; exact List.perm_append_comm
    have := hrot (R.copies.flatMap fun a => (blockDecls a).map (·.1)) (R.cphis.map (·.dst))
      (R.post.flatMap (fun s => s.dsts.map (·.1)) ++ l₂.flatMap fun a => (blockDecls a).map (·.1))
    simpa only [List.append_assoc] using this
  rw [hperm.nodup_iff, List.nodup_append, List.nodup_append]
  refine ⟨⟨hcaller_nd, hcopies_props.1, fun a ha b hb hab => ?_⟩, hcphis_props.1, fun a ha b hb hab => ?_⟩
  · subst hab
    have := hcaller_lt a ha
    have := (hcopies_props.2 a hb).1
    omega
  · subst hab
    rcases List.mem_append.mp ha with ha | ha
    · have := hcaller_lt a ha
      have := (hcphis_props.2 a hb).1
      omega
    · have h1 := (hcopies_props.2 a ha).2
      have h2 := (hcphis_props.2 a hb).2
      rw [h1] at h2; cases h2

/-! ## Section 5: Generic `mkDomTree`, `defsOf` helpers, and `full_preserves_hPreWith` -/

theorem HInst.skel_args_mapOps (σ : Operand → Operand) (i : HInst) :
    (i.mapOps σ).skel.args = i.skel.args.map σ := by
  have hfm : ∀ args : List AggArg,
      (args.map (AggArg.mapOp σ)).filterMap AggArg.operand? = (args.filterMap AggArg.operand?).map σ := by
    intro args
    induction args with
    | nil => rfl
    | cons a rest ih =>
      cases a with
      | op o => simp [AggArg.mapOp, AggArg.operand?, ih]
      | zero ty => simp [AggArg.mapOp, AggArg.operand?, ih, List.filterMap_cons]
  cases i with
  | base i =>
    cases i <;> simp [HInst.mapOps, HInst.skel, Inst.mapOps, Inst.args]
  | aggMake _ args => simp [HInst.mapOps, HInst.skel, Inst.args, hfm]
  | enumMake _ _ args => simp [HInst.mapOps, HInst.skel, Inst.args, hfm]
  | _ => simp [HInst.mapOps, HInst.skel, Inst.args]

theorem HTerm.skel_args_mapOps (σ : Operand → Operand) (t : HTerm) :
    (t.mapOps σ).skel.args = t.skel.args.map σ := by
  cases t with
  | base t => cases t <;> simp [HTerm.mapOps, HTerm.skel, Term.mapOps, Term.args, List.map_map, Function.comp_def]
  | _ => simp [HTerm.mapOps, HTerm.skel, Term.args]

theorem HTerm.skel_args_relabel (β : Nat → Nat) (t : HTerm) :
    (t.relabel β).skel.args = t.skel.args := by
  cases t with
  | base t => cases t <;> simp [HTerm.relabel, HTerm.skel, Term.args, List.map_map, Function.comp_def]
  | _ => simp [HTerm.relabel, HTerm.skel, Term.args]

theorem defsOf_param {F : Func} (hnd : ((Steps.defList F).map (·.1)).Nodup) {p : Nat × Ty}
    (hp : p ∈ F.params) : (Steps.defsOf F).find? p.1 = some .param := by
  rw [Steps.defsOf, Steps.NatMap.find?_ofList]
  exact lookup_of_nodup_map hnd (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

theorem defsOf_phi {F : Func} (hnd : ((Steps.defList F).map (·.1)).Nodup) {b : Block} (hb : b ∈ F.blocks)
    {φ : Phi} (hφ : φ ∈ b.phis) : (Steps.defsOf F).find? φ.dst = some (.phi b.id) := by
  rw [Steps.defsOf, Steps.NatMap.find?_ofList]
  exact lookup_of_nodup_map hnd (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨b, hb, List.mem_append_left _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)⟩))

theorem defsOf_stmt {F : Func} (hnd : ((Steps.defList F).map (·.1)).Nodup) {b : Block} (hb : b ∈ F.blocks)
    {j : Nat} {s : Stmt} (hs : b.body[j]? = some s) {d : Nat × Ty} (hd : d ∈ s.dsts) :
    (Steps.defsOf F).find? d.1 = some (.stmt b.id j) := by
  rw [Steps.defsOf, Steps.NatMap.find?_ofList]
  exact lookup_of_nodup_map hnd (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨b, hb, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(s, j), List.mem_zipIdx_iff_getElem?.mpr hs, List.mem_map.mpr ⟨d, hd, rfl⟩⟩)⟩))

theorem filterMap_lookup_of_nodup {α : Type} : ∀ {l : List Block}, (l.map (·.id)).Nodup →
    ∀ (f : Block → Option α) (x : Nat),
      (l.filterMap fun b => (f b).map (b.id, ·)).lookup x =
        match l.find? (·.id == x) with
        | some b => f b
        | none => none
  | [], _, _, _ => rfl
  | a :: l, hnd, f, x => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.filterMap_cons, List.find?_cons]
    by_cases hax : a.id = x
    · subst hax
      simp only [beq_self_eq_true]
      cases hfa : f a with
      | none =>
        simp only [Option.map_none, filterMap_lookup_of_nodup hnd.2 f a.id]
        have hnone : l.find? (·.id == a.id) = none :=
          List.find?_eq_none.mpr fun b hb he => hnd.1 ((beq_iff_eq.mp he) ▸ List.mem_map_of_mem hb)
        rw [hnone]
      | some v =>
        simp only [Option.map_some, List.lookup, beq_self_eq_true]
    · have hb1 : (a.id == x) = false := by simpa using hax
      have hb2 : (x == a.id) = false := by simpa using Ne.symm hax
      simp only [hb1]
      cases hfa : f a with
      | none => exact filterMap_lookup_of_nodup hnd.2 f x
      | some v => simp only [Option.map_some, List.lookup, hb2, filterMap_lookup_of_nodup hnd.2 f x]

open Classical in
/-- Build a `DomTree` (with `euler := []`, `size := pe + F.blocks.length + 1`) from mathematical
    specifications `inR`, `idomFn`, `postFn` on the blocks of `F`. -/
noncomputable def mkDomTree (F : Func) (inR : Nat → Prop) (idomFn : Nat → Option Nat)
    (postFn : Nat → Nat) (pe : Nat) : Steps.DomTree where
  reach := Steps.NatMap.ofList (F.blocks.filterMap fun b =>
    (if inR b.id then some () else none).map (b.id, ·))
  idom := Steps.NatMap.ofList (F.blocks.filterMap fun b =>
    (if inR b.id then idomFn b.id else none).map (b.id, ·))
  post := Steps.NatMap.ofList (F.blocks.filterMap fun b =>
    (if inR b.id then some (postFn b.id) else none).map (b.id, ·))
  size := pe + F.blocks.length + 1
  euler := []
  eulerLen := 0

theorem mkDomTree_eulerCheck (F : Func) (inR : Nat → Prop) (idomFn : Nat → Option Nat)
    (postFn : Nat → Nat) (pe : Nat) :
    (mkDomTree F inR idomFn postFn pe).eulerCheck = true := rfl

theorem mkDomTree_ancE (F : Func) (inR : Nat → Prop) (idomFn : Nat → Option Nat)
    (postFn : Nat → Nat) (pe : Nat) (d b : Nat) :
    (mkDomTree F inR idomFn postFn pe).ancE d b = (mkDomTree F inR idomFn postFn pe).anc d b := rfl

theorem mkDomTree_reach {F : Func} (hnd : (F.blocks.map (·.id)).Nodup) (inR : Nat → Prop)
    (idomFn : Nat → Option Nat) (postFn : Nat → Nat) (pe x : Nat) :
    ((mkDomTree F inR idomFn postFn pe).reach.find? x).isSome = true ↔
      (∃ blk ∈ F.blocks, blk.id = x) ∧ inR x := by
  classical
  simp only [mkDomTree, Steps.NatMap.find?_ofList, filterMap_lookup_of_nodup hnd]
  cases hf : F.blocks.find? (·.id == x) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨⟨blk, hblk, rfl⟩, -⟩
    have := List.find?_eq_none.mp hf blk hblk
    simp at this
  | some blk =>
    have hbm := List.mem_of_find?_eq_some hf
    have hid : blk.id = x := by simpa using List.find?_some hf
    have hex : ∃ b ∈ F.blocks, b.id = x := ⟨blk, hbm, hid⟩
    simp only [hid]
    by_cases h : inR x <;> simp [h, hex]

open Classical in
theorem mkDomTree_idom {F : Func} (hnd : (F.blocks.map (·.id)).Nodup) (inR : Nat → Prop)
    (idomFn : Nat → Option Nat) (postFn : Nat → Nat) (pe x : Nat) :
    (mkDomTree F inR idomFn postFn pe).idom.find? x =
      if (∃ blk ∈ F.blocks, blk.id = x) ∧ inR x then idomFn x else none := by
  simp only [mkDomTree, Steps.NatMap.find?_ofList, filterMap_lookup_of_nodup hnd]
  cases hf : F.blocks.find? (·.id == x) with
  | none =>
    have hne : ¬ (∃ blk ∈ F.blocks, blk.id = x) := by
      rintro ⟨blk, hblk, rfl⟩
      have := List.find?_eq_none.mp hf blk hblk; simp at this
    simp [hne]
  | some blk =>
    have hbm := List.mem_of_find?_eq_some hf
    have hid : blk.id = x := by simpa using List.find?_some hf
    have hex : ∃ b ∈ F.blocks, b.id = x := ⟨blk, hbm, hid⟩
    simp only [hid]
    by_cases h : inR x <;> simp [h, hex]

open Classical in
theorem mkDomTree_post {F : Func} (hnd : (F.blocks.map (·.id)).Nodup) (inR : Nat → Prop)
    (idomFn : Nat → Option Nat) (postFn : Nat → Nat) (pe x : Nat) :
    (mkDomTree F inR idomFn postFn pe).post.find? x =
      if (∃ blk ∈ F.blocks, blk.id = x) ∧ inR x then some (postFn x) else none := by
  simp only [mkDomTree, Steps.NatMap.find?_ofList, filterMap_lookup_of_nodup hnd]
  cases hf : F.blocks.find? (·.id == x) with
  | none =>
    have hne : ¬ (∃ blk ∈ F.blocks, blk.id = x) := by
      rintro ⟨blk, hblk, rfl⟩
      have := List.find?_eq_none.mp hf blk hblk; simp at this
    simp [hne]
  | some blk =>
    have hbm := List.mem_of_find?_eq_some hf
    have hid : blk.id = x := by simpa using List.find?_some hf
    have hex : ∃ b ∈ F.blocks, b.id = x := ⟨blk, hbm, hid⟩
    simp only [hid]
    by_cases h : inR x <;> simp [h, hex]

theorem mkDomTree_anc_of_Anc {F : Func} (hnd : (F.blocks.map (·.id)).Nodup)
    (inR : Nat → Prop) (idomFn : Nat → Option Nat) (postFn : Nat → Nat) (pe : Nat)
    (hstep : ∀ b p, (∃ blk ∈ F.blocks, blk.id = b) → inR b → idomFn b = some p →
      (∃ blk ∈ F.blocks, blk.id = p) ∧ inR p ∧ postFn b < postFn p ∧ postFn p ≤ pe)
    {d b : Nat} (hanc : (mkDomTree F inR idomFn postFn pe).Anc d b)
    (hbm : ∃ blk ∈ F.blocks, blk.id = b) (hrb : inR b) :
    (mkDomTree F inR idomFn postFn pe).anc d b = true := by
  classical
  set T := mkDomTree F inR idomFn postFn pe
  have hst : ∀ u v, T.idom.find? u = some v →
      ∃ ku kv, T.post.find? u = some ku ∧ T.post.find? v = some kv ∧ ku < kv := by
    intro u v huv
    rw [mkDomTree_idom hnd] at huv
    split at huv
    · next h =>
      obtain ⟨hvm, hvr, hlt, -⟩ := hstep u v h.1 h.2 huv
      exact ⟨postFn u, postFn v, by rw [mkDomTree_post hnd]; simp [h.1, h.2],
        by rw [mkDomTree_post hnd]; simp [hvm, hvr], hlt⟩
    · cases huv
  cases hanc with
  | refl =>
    unfold Steps.DomTree.anc
    show T.ancAux d (pe + F.blocks.length + 1) d = true
    simp [Steps.DomTree.ancAux]
  | step hp ha =>
    have hpost_b : T.post.find? b = some (postFn b) := by rw [mkDomTree_post hnd]; simp [hbm, hrb]
    have go : ∀ {u v : Nat}, T.Anc v u → (∃ ku, T.post.find? u = some ku ∧ ku ≤ pe) →
        ∃ kv, T.post.find? v = some kv ∧ kv ≤ pe := by
      intro u v ha'
      induction ha' with
      | refl => exact id
      | step hp' _ ih =>
        intro _
        rw [mkDomTree_idom hnd] at hp'
        split at hp'
        · next h =>
          obtain ⟨hvm, hvr, _, hle⟩ := hstep _ _ h.1 h.2 hp'
          exact ih ⟨postFn _, by rw [mkDomTree_post hnd]; simp [hvm, hvr], hle⟩
        · cases hp'
    have hpost_d : ∃ kd, T.post.find? d = some kd ∧ kd ≤ pe := by
      rw [mkDomTree_idom hnd] at hp
      split at hp
      · next h =>
        obtain ⟨hvm, hvr, _, hle⟩ := hstep _ _ h.1 h.2 hp
        exact go ha ⟨postFn _, by rw [mkDomTree_post hnd]; simp [hvm, hvr], hle⟩
      · cases hp
    obtain ⟨kd, hkd, hle⟩ := hpost_d
    exact anc_ancAux_of_post hst (.step hp ha) hpost_b hkd (pe + F.blocks.length + 1) (by omega)

theorem mkDomTree_valid {F : Func} {e : Block} (he : F.blocks.head? = some e)
    (hnd : (F.blocks.map (·.id)).Nodup)
    (inR : Nat → Prop) (idomFn : Nat → Option Nat) (postFn : Nat → Nat)
    (heR : inR e.id) (heIdom : idomFn e.id = none)
    (hpar : ∀ blk ∈ F.blocks, inR blk.id → blk.id ≠ e.id →
      ∃ d, idomFn blk.id = some d ∧ (∃ bd ∈ F.blocks, bd.id = d) ∧ inR d ∧
        postFn blk.id < postFn d ∧ postFn d ≤ postFn e.id)
    (hedge : ∀ blk ∈ F.blocks, inR blk.id → ∀ b ∈ blk.term.succs,
      (∃ bb ∈ F.blocks, bb.id = b) ∧ inR b ∧
      (b = e.id ∨ ∃ d, idomFn b = some d ∧ (d = e.id ∨ (mkDomTree F inR idomFn postFn (postFn e.id)).Anc d blk.id))) :
    (mkDomTree F inR idomFn postFn (postFn e.id)).valid F = true ∧
    ∀ {d b : Nat}, (mkDomTree F inR idomFn postFn (postFn e.id)).Anc d b →
      (∃ blk ∈ F.blocks, blk.id = b) → inR b →
      (mkDomTree F inR idomFn postFn (postFn e.id)).anc d b = true := by
  set pe := postFn e.id
  set T := mkDomTree F inR idomFn postFn pe
  have hem : e ∈ F.blocks := List.mem_of_mem_head? he
  have hstep : ∀ b p, (∃ blk ∈ F.blocks, blk.id = b) → inR b → idomFn b = some p →
      (∃ blk ∈ F.blocks, blk.id = p) ∧ inR p ∧ postFn b < postFn p ∧ postFn p ≤ pe := by
    intro b p ⟨blk, hblk, hbid⟩ hrb hp
    subst hbid
    by_cases hbe : blk.id = e.id
    · rw [hbe, heIdom] at hp; cases hp
    · obtain ⟨d, hd, hdm, hdr, hlt, hle⟩ := hpar blk hblk hrb hbe
      rw [hd] at hp; cases hp
      exact ⟨hdm, hdr, hlt, hle⟩
  have hanc : ∀ {d b : Nat}, T.Anc d b → (∃ blk ∈ F.blocks, blk.id = b) → inR b → T.anc d b = true :=
    fun hanc hbm hrb => mkDomTree_anc_of_Anc hnd inR idomFn postFn pe hstep hanc hbm hrb
  refine ⟨?_, hanc⟩
  unfold Steps.DomTree.valid
  rw [he]
  dsimp only
  have hre : (T.reach.find? e.id).isSome = true := (mkDomTree_reach hnd ..).mpr ⟨⟨e, hem, rfl⟩, heR⟩
  have hid_e : (T.idom.find? e.id).isNone = true := by
    rw [mkDomTree_idom hnd]; simp [heIdom]
  have hpost_e : T.post.find? e.id = some pe := by
    have hex : ∃ b ∈ F.blocks, b.id = e.id := ⟨e, hem, rfl⟩
    rw [mkDomTree_post hnd]; simp [hex, heR, pe]
  have hsize : Nat.ble F.blocks.length T.size = true := Nat.ble_eq.mpr (by simp [T, mkDomTree]; omega)
  have heuler : T.eulerCheck = true := rfl
  simp only [hre, hid_e, hsize, heuler, hpost_e, Bool.true_and, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq]
  intro blk hblk
  by_cases hrb : inR blk.id
  · right
    constructor
    · by_cases hbe : blk.id = e.id
      · exact .inl hbe
      · right
        obtain ⟨d, hd, hdm, hdr, hlt, hle⟩ := hpar blk hblk hrb hbe
        have hex : ∃ b ∈ F.blocks, b.id = blk.id := ⟨blk, hblk, rfl⟩
        have hid_b : T.idom.find? blk.id = some d := by
          rw [mkDomTree_idom hnd]; simp [hex, hrb, hd]
        have hpb : T.post.find? blk.id = some (postFn blk.id) := by
          rw [mkDomTree_post hnd]; simp [hex, hrb]
        have hpd : T.post.find? d = some (postFn d) := by
          rw [mkDomTree_post hnd]; simp [hdm, hdr]
        have hrd : (T.reach.find? d).isSome = true := (mkDomTree_reach hnd ..).mpr ⟨hdm, hdr⟩
        have hsd : ((Steps.succMap F).find? d).isSome = true := by
          obtain ⟨bd, hbd, rfl⟩ := hdm
          rw [Steps.succMap, Steps.NatMap.find?_ofList, Steps.lookup_succs (Steps.block?_of_mem hnd hbd)]
          rfl
        simp [hid_b, hpb, hpd, hrd, hsd, Nat.blt_eq.mpr hlt, Nat.ble_eq.mpr hle]
    · intro b hb
      rw [Steps.succMap_find F blk.id (Steps.block?_of_mem hnd hblk)] at hb
      obtain ⟨hbm, hrb', hdom⟩ := hedge blk hblk hrb b hb
      refine ⟨(mkDomTree_reach hnd ..).mpr ⟨hbm, hrb'⟩, ?_⟩
      rcases hdom with rfl | ⟨d, hd, hde⟩
      · exact .inl rfl
      · right
        have hid_b : T.idom.find? b = some d := by
          rw [mkDomTree_idom hnd]; simp [hbm, hrb', hd]
        rw [hid_b]
        simp only [Bool.or_eq_true, beq_iff_eq]
        rcases hde with rfl | ha
        · exact .inl rfl
        · exact .inr (hanc ha ⟨blk, hblk, rfl⟩ hrb)
  · left
    cases h : (T.reach.find? blk.id).isSome with
    | false => rfl
    | true => exact absurd ((mkDomTree_reach hnd ..).mp h).2 hrb

/-- Extract `valid` step facts for an arbitrary valid `DomTree`. -/
theorem valid_step_facts {F : Func} {T : Steps.DomTree} {e : Block} (hv : T.valid F = true)
    (he : F.blocks.head? = some e) :
    ∃ pe, T.post.find? e.id = some pe ∧
      ∀ blk ∈ F.blocks, (T.reach.find? blk.id).isSome = true → blk.id ≠ e.id →
        ∃ d kb kd, T.idom.find? blk.id = some d ∧ T.post.find? blk.id = some kb ∧
          T.post.find? d = some kd ∧ (T.reach.find? d).isSome = true ∧
          (∃ bd ∈ F.blocks, bd.id = d) ∧ kb < kd ∧ kd ≤ pe := by
  unfold Steps.DomTree.valid at hv
  rw [he] at hv
  dsimp only at hv
  simp only [Bool.and_eq_true] at hv
  have hblocks := hv.2
  cases hpe : T.post.find? e.id with
  | none => rw [hpe] at hblocks; cases hblocks
  | some pe =>
    rw [hpe] at hblocks
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hblocks
    refine ⟨pe, rfl, fun blk hblk hrb hne => ?_⟩
    rcases hblocks blk hblk with h | ⟨hpar, _⟩
    · rw [hrb] at h; cases h
    rcases hpar with hbe | hpar
    · exact absurd hbe hne
    cases hi : T.idom.find? blk.id with
    | none => rw [hi] at hpar; cases hpar
    | some d =>
      cases hkb : T.post.find? blk.id with
      | none => rw [hi, hkb] at hpar; cases hpar
      | some kb =>
        rw [hi, hkb] at hpar
        simp only [Bool.and_eq_true] at hpar
        cases hkd : T.post.find? d with
        | none => rw [hkd] at hpar; cases hpar.2
        | some kd =>
          rw [hkd] at hpar
          simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hpar
          have hdm : ∃ bd ∈ F.blocks, bd.id = d := by
            have hsd := hpar.1.2
            rw [Steps.succMap, Steps.NatMap.find?_ofList] at hsd
            obtain ⟨ss, hss⟩ := Option.isSome_iff_exists.mp hsd
            have hmem := Steps.mem_of_lookup hss
            obtain ⟨bd, hbd, heq⟩ := List.mem_map.mp hmem
            exact ⟨bd, hbd, (Prod.mk.inj heq).1⟩
          exact ⟨d, kb, kd, rfl, rfl, hkd, hpar.1.1, hdm, hpar.2.1, hpar.2.2⟩

/-- Helper: `useOkE` when `T.euler = []`. -/
theorem useOkE_of_anc {F : Func} {T : Steps.DomTree} (he : T.euler = []) (b k : Nat) (o : Operand)
    (h : match o with
      | .var v =>
        (Steps.defsOf F).find? v = some .param ∨
        (∃ d, (Steps.defsOf F).find? v = some (.phi d) ∧ (d = b ∨ (d ≠ b ∧ T.anc d b = true))) ∨
        (∃ d j, (Steps.defsOf F).find? v = some (.stmt d j) ∧ ((d = b ∧ j < k) ∨ (d ≠ b ∧ T.anc d b = true)))
      | _ => True) :
    Steps.useOkE (Steps.defsOf F) T b k o = true := by
  cases o with
  | imm => rfl
  | var v =>
    simp only [Steps.useOkE, Steps.DomTree.ancE, he, List.isEmpty_nil, ↓reduceIte]
    rcases h with hp | ⟨d, hd, hdb⟩ | ⟨d, j, hd, hdb⟩
    · simp [hp]
    · rw [hd]
      rcases hdb with rfl | ⟨hne, ha⟩ <;> simp [*]
    · rw [hd]
      rcases hdb with ⟨rfl, hlt⟩ | ⟨hne, ha⟩ <;> simp [*]

/-- Helper: `phiUseOkE` when `T.euler = []`. -/
theorem phiUseOkE_of_anc {F : Func} {T : Steps.DomTree} (he : T.euler = []) (p : Nat) (o : Operand)
    (h : match o with
      | .var v =>
        (Steps.defsOf F).find? v = some .param ∨
        (∃ d, (Steps.defsOf F).find? v = some (.phi d) ∧ T.anc d p = true) ∨
        (∃ d j, (Steps.defsOf F).find? v = some (.stmt d j) ∧ T.anc d p = true)
      | _ => True) :
    Steps.phiUseOkE (Steps.defsOf F) T p o = true := by
  cases o with
  | imm => rfl
  | var v =>
    simp only [Steps.phiUseOkE, Steps.DomTree.ancE, he, List.isEmpty_nil, ↓reduceIte]
    rcases h with hp | ⟨d, hd, ha⟩ | ⟨d, j, hd, ha⟩
    · simp [hp]
    · simp [hd, ha]
    · simp [hd, ha]

/-- Helper: build `ssa F T = true` from per-block checks. -/
theorem ssa_intro {F : Func} {T : Steps.DomTree}
    (hnd : ((Steps.defList F).map (·.1)).Nodup) (heuler : T.eulerCheck = true)
    (hblk : ∀ b ∈ F.blocks, (T.reach.find? b.id).isSome = true →
      (∀ phi ∈ b.phis, ∀ op ∈ phi.incoming, (T.reach.find? op.2).isSome = true →
        Steps.phiUseOkE (Steps.defsOf F) T op.2 op.1 = true) ∧
      (∀ k s, b.body[k]? = some s → ∀ o ∈ s.inst.args, Steps.useOkE (Steps.defsOf F) T b.id k o = true) ∧
      (∀ o ∈ b.term.args, Steps.useOkE (Steps.defsOf F) T b.id b.body.length o = true)) :
    Steps.ssa F T = true := by
  rw [Steps.ssa_eq_old]
  simp only [Bool.and_eq_true, distinct_of_nodup hnd, heuler, true_and, List.all_eq_true, Bool.or_eq_true]
  intro b hb
  cases hr : T.reach.find? b.id with
  | none => exact .inl rfl
  | some _ =>
    right
    obtain ⟨hph, hbd, htm⟩ := hblk b hb (by simp [hr])
    refine ⟨⟨fun phi hφ op hop => ?_, fun sk hsk o ho => ?_⟩, htm⟩
    · cases hr2 : T.reach.find? op.2 with
      | none => exact .inl rfl
      | some _ => exact .inr (hph phi hφ op hop (by simp [hr2]))
    · exact hbd sk.2 sk.1 (List.mem_zipIdx_iff_getElem?.mp hsk) o ho

/-- Lift `Tf.Anc d b` to `T'.Anc d b` whenever `T'.idom` agrees with `Tf.idom` on every block in `P`
    and `P` is closed under `Tf.idom`. -/
theorem anc_lift {T₁ T₂ : Steps.DomTree} {P : Nat → Prop}
    (hclosed : ∀ u v, P u → T₁.idom.find? u = some v → P v)
    (hagree : ∀ u v, P u → T₁.idom.find? u = some v → T₂.idom.find? u = some v)
    {d b : Nat} (hanc : T₁.Anc d b) (hb : P b) : T₂.Anc d b := by
  induction hanc with
  | refl => exact .refl
  | step hp _ ih => exact .step (hagree _ _ hb hp) (ih (hclosed _ _ hb hp))

/-- Lift `Tg.Anc d u` to `Tf'.Anc (nu blks d) (nu blks u)` inside copied blocks `R_g`. -/
theorem anc_lift_map {T₁ T₂ : Steps.DomTree} {P : Nat → Prop} {β : Nat → Nat}
    (hclosed : ∀ u v, P u → T₁.idom.find? u = some v → P v)
    (hagree : ∀ u v, P u → T₁.idom.find? u = some v → T₂.idom.find? (β u) = some (β v))
    {d u : Nat} (hanc : T₁.Anc d u) (hu : P u) : T₂.Anc (β d) (β u) := by
  induction hanc with
  | refl => exact .refl
  | step hp _ ih => exact .step (hagree _ _ hu hp) (ih (hclosed _ _ hu hp))

/-- In Case 3 (`R.b.id` split into `R.b'` and `R.C`), lift `Tf.Anc d x` into `Tf'`:
    - if `d = R.b.id` and `x ≠ R.b.id`: `Tf'.Anc R.c x`!
    - in general: `Tf'.Anc d x` (using `Tf'.Anc R.b.id R.c`). -/
theorem anc_lift_split {T₁ T₂ : Steps.DomTree} {P : Nat → Prop} {bId cId : Nat}
    (hclosed : ∀ u v, P u → T₁.idom.find? u = some v → P v)
    (hagree_ne : ∀ u v, P u → T₁.idom.find? u = some v → v ≠ bId → T₂.idom.find? u = some v)
    (hagree_eq : ∀ u, P u → T₁.idom.find? u = some bId → T₂.idom.find? u = some cId)
    (hbc : T₂.Anc bId cId) :
    (∀ {x : Nat}, T₁.Anc bId x → P x → x ≠ bId → T₂.Anc cId x) ∧
    (∀ {d x : Nat}, T₁.Anc d x → P x → T₂.Anc d x) := by
  have hstrict : ∀ {x : Nat}, T₁.Anc bId x → P x → x ≠ bId → T₂.Anc cId x := by
    intro x hanc
    induction hanc with
    | refl => intro _ hne; exact absurd rfl hne
    | @step u v hp ha ih =>
      intro hu _
      by_cases hv : v = bId
      · subst hv
        exact .step (hagree_eq u hu hp) .refl
      · exact .step (hagree_ne u v hu hp hv) (ih (hclosed u v hu hp) hv)
  refine ⟨hstrict, fun {d x} hanc hx => ?_⟩
  induction hanc with
  | refl => exact .refl
  | @step u v hp ha ih =>
    by_cases hv : v = bId
    · subst hv
      exact ((ih (hclosed u _ hx hp)).trans hbc).trans (Steps.DomTree.Anc.step (hagree_eq u hx hp) .refl)
    · exact .step (hagree_ne u v hx hp hv) (ih (hclosed u v hx hp))

/-- Restrict a valid `DomTree` `Tf` to exact reachability `∃ bs, Path f.skel e.id x bs`,
    with `euler := []`. -/
theorem restrict_hPreWith {f : HFunc} {Tf : Steps.DomTree} {e : HBlock}
    (hpf : hPreWith f.skel Tf = true) (he : f.blocks.head? = some e) :
    let inR := fun x => ∃ bs, Steps.Path f.skel e.id x bs
    let pe := (Tf.post.find? e.id).getD 0
    let T' := mkDomTree f.skel inR (fun x => Tf.idom.find? x) (fun x => (Tf.post.find? x).getD 0) pe
    T'.valid f.skel = true ∧
    (∀ {d x}, Tf.Anc d x → inR x → T'.Anc d x ∧ T'.anc d x = true) := by
  intro inR pe T'
  have hvf := hPreWith_valid hpf
  have hfnd := hPreWith_ids hpf
  have hesk : f.skel.blocks.head? = some e.skel := skel_head f he
  obtain ⟨pe₀, hpe₀, hst⟩ := valid_step_facts hvf hesk
  have hpe₀' : Tf.post.find? e.id = some pe₀ := hpe₀
  have hclosed : ∀ u v, inR u → Tf.idom.find? u = some v → inR v := by
    intro u v ⟨bs, hp⟩ huv
    have hvmem : v ∈ bs := Steps.DomTree.dominates hvf hesk hp (.step huv .refl)
    obtain ⟨bs', hp', -⟩ := path_prefix hp hvmem
    exact ⟨bs', hp'⟩
  have hinR_mem : ∀ x, inR x → ∃ blk ∈ f.skel.blocks, blk.id = x := by
    intro x ⟨bs, hp⟩
    cases hp with
    | start => exact ⟨e.skel, List.mem_of_mem_head? hesk, rfl⟩
    | edge _ hedge =>
      obtain ⟨blk, hblk, hsucc⟩ := hedge
      obtain ⟨_, _, _, _, hfblk⟩ := cfgOk_spec (hPreWith_cfgOk hpf)
      exact ((hfblk blk (List.mem_of_find?_eq_some hblk)).1 x hsucc).2
  have hvalid := mkDomTree_valid hesk hfnd inR (fun x => Tf.idom.find? x)
    (fun x => (Tf.post.find? x).getD 0) ⟨[e.id], .start⟩ (Steps.DomTree.valid_entry_core hvf hesk).2
    (fun blk hblk hrb hne => by
      have hrt := path_reach hvf hesk hrb.choose_spec
      obtain ⟨d, kb, kd, hid, hkb, hkd, -, hdm, hlt, hle⟩ := hst blk hblk hrt hne
      exact ⟨d, hid, hdm, hclosed blk.id d hrb hid, by simp [hkb, hkd, hlt], by simp [hkd, hpe₀, hle]⟩)
    (fun blk hblk hrb b hb => by
      have hedge : Steps.Edge f.skel blk.id b := ⟨blk, Steps.block?_of_mem hfnd hblk, hb⟩
      have hrb' : inR b := ⟨b :: hrb.choose, .edge hrb.choose_spec hedge⟩
      refine ⟨hinR_mem b hrb', hrb', ?_⟩
      by_cases hbe : b = e.id
      · exact .inl hbe
      · right
        have hrt := path_reach hvf hesk hrb.choose_spec
        obtain ⟨d, hid, hanc⟩ := Steps.DomTree.valid_edge_ne hvf hesk hrt hedge hbe
        refine ⟨d, hid, .inr (anc_lift hclosed (fun u v hu huv => ?_) hanc hrb)⟩
        rw [mkDomTree_idom hfnd]; simp [hinR_mem u hu, hu, huv])
  refine ⟨hvalid.1, fun {d x} hanc hx => ?_⟩
  have hanc' : T'.Anc d x := anc_lift hclosed (fun u v hu huv => by
    rw [mkDomTree_idom hfnd]; simp [hinR_mem u hu, hu, huv]) hanc hx
  exact ⟨hanc', hvalid.2 hanc' (hinR_mem x hx) hx⟩

/-- What `defsOf (fraw f R).skel` maps every value to, in terms of `f` and `g`. -/
theorem Raw.OkW.defsOf_full {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) (hbd : runsSrcDisjoint R.blks = true)
    (hcnd : ∀ φ ∈ R.cphis, inDst R.vals φ.dst = false) :
    let F' := (fraw f R).skel
    let D' := Steps.defsOf F'
    (∀ p ∈ f.params, D'.find? p.1 = some .param) ∧
    (∀ B ∈ f.blocks, B.id ≠ R.b.id →
      (∀ φ ∈ B.phis, D'.find? φ.dst = some (.phi B.id)) ∧
      (∀ j s, B.body[j]? = some s → ∀ d ∈ s.dsts, D'.find? d.1 = some (.stmt B.id j))) ∧
    (∀ φ ∈ R.b.phis, D'.find? φ.dst = some (.phi R.b.id)) ∧
    (∀ j s, R.pre[j]? = some s → ∀ d ∈ s.dsts, D'.find? d.1 = some (.stmt R.b.id j)) ∧
    (∀ φ ∈ R.cphis, D'.find? φ.dst = some (.phi R.c)) ∧
    (∀ j s, R.post[j]? = some s → ∀ d ∈ s.dsts, D'.find? d.1 = some (.stmt R.c j)) ∧
    (∀ p z blk, (p, z) ∈ runPairs R.blks → g.block? p = some blk →
      (∀ φ ∈ blk.phis, D'.find? (nu R.vals φ.dst) = some (.phi z)) ∧
      (∀ j s, blk.body[j]? = some s → ∀ d ∈ s.dsts, D'.find? (nu R.vals d.1) = some (.stmt z j))) := by
  intro F' D'
  have hnd := hok.defList_nodup hbd hcnd
  have hmem_F' : ∀ {X : HBlock}, X ∈ (fraw f R).blocks → X.skel ∈ F'.blocks := fun h =>
    List.mem_map_of_mem h
  refine ⟨fun p hp => defsOf_param hnd hp, fun B hB hne => ⟨fun φ hφ => ?_, fun j s hs d hd => ?_⟩,
    fun φ hφ => ?_, fun j s hs d hd => ?_, fun φ hφ => ?_, fun j s hs d hd => ?_,
    fun p z blk hpz hgb => ⟨fun φ hφ => ?_, fun j s hs d hd => ?_⟩⟩
  · have hmemB := hmem_F' (hok.mem_blocks_iff.mpr (.inl ⟨B, hB, hne, rfl⟩))
    have hφ' : ∃ φ' ∈ (R.fix B).skel.phis, φ'.dst = φ.dst := by
      simp only [H.HBlock.skel, Raw.fix, fixBlock]
      by_cases hc : R.b.term.succs.contains B.id = true
      · simp only [hc, ↓reduceIte]
        exact ⟨mapPhi R.sub (retarget R.b.id R.c φ),
          List.mem_map_of_mem (List.mem_map_of_mem hφ), rfl⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨mapPhi R.sub φ, List.mem_map_of_mem hφ, rfl⟩
    obtain ⟨φ', hφ', hdst⟩ := hφ'
    rw [← hdst]
    exact defsOf_phi hnd hmemB hφ'
  · have hmemB := hmem_F' (hok.mem_blocks_iff.mpr (.inl ⟨B, hB, hne, rfl⟩))
    have hs' : (R.fix B).skel.body[j]? = some ⟨s.dsts, (s.inst.mapOps R.sub).skel⟩ := by
      simp [H.HBlock.skel, Raw.fix, fixBlock, List.getElem?_map, hs, HStmt.mapOps]
    exact defsOf_stmt hnd hmemB hs' hd
  · have hmemB := hmem_F' (hok.mem_blocks_iff.mpr (.inr (.inl rfl)))
    have hφ' : ∃ φ' ∈ (R.fix R.b').skel.phis, φ'.dst = φ.dst := by
      simp only [H.HBlock.skel, Raw.fix, fixBlock, Raw.b']
      by_cases hc : R.b.term.succs.contains R.b.id = true
      · simp only [hc, ↓reduceIte]
        exact ⟨mapPhi R.sub (retarget R.b.id R.c φ),
          List.mem_map_of_mem (List.mem_map_of_mem hφ), rfl⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨mapPhi R.sub φ, List.mem_map_of_mem hφ, rfl⟩
    obtain ⟨φ', hφ', hdst⟩ := hφ'
    rw [← hdst]
    exact defsOf_phi hnd hmemB hφ'
  · have hmemB := hmem_F' (hok.mem_blocks_iff.mpr (.inr (.inl rfl)))
    have hs' : (R.fix R.b').skel.body[j]? = some ⟨s.dsts, (s.inst.mapOps R.sub).skel⟩ := by
      simp [H.HBlock.skel, Raw.fix, fixBlock, Raw.b', List.getElem?_map, hs, HStmt.mapOps]
    exact defsOf_stmt hnd hmemB hs' hd
  · have hmemC := hmem_F' (hok.mem_blocks_iff.mpr (.inr (.inr (.inr rfl))))
    exact defsOf_phi hnd hmemC hφ
  · have hmemC := hmem_F' (hok.mem_blocks_iff.mpr (.inr (.inr (.inr rfl))))
    have hs' : R.C.skel.body[j]? = some ⟨s.dsts, (s.inst.mapOps R.sub).skel⟩ := by
      simp [H.HBlock.skel, Raw.C, List.getElem?_map, hs, HStmt.mapOps]
    exact defsOf_stmt hnd hmemC hs' hd
  · obtain ⟨cp, hcp, blk', hgb', _, rfl⟩ := forall₂_left_mem hok.copies hpz
    rw [hgb] at hgb'; cases hgb'
    have hmemCp := hmem_F' (hok.mem_blocks_iff.mpr (.inr (.inr (.inl hcp))))
    have hφ' : copyPhi (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) φ ∈
        (copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c z blk).skel.phis :=
      List.mem_map_of_mem hφ
    exact defsOf_phi hnd hmemCp hφ'
  · obtain ⟨cp, hcp, blk', hgb', _, rfl⟩ := forall₂_left_mem hok.copies hpz
    rw [hgb] at hgb'; cases hgb'
    have hmemCp := hmem_F' (hok.mem_blocks_iff.mpr (.inr (.inr (.inl hcp))))
    have hs' : (copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c z blk).skel.body[j]? =
        some ⟨s.dsts.map (fun d => (nu R.vals d.1, d.2)), (s.inst.mapOps (sigma g.params R.args R.vals)).skel⟩ := by
      simp [H.HBlock.skel, copyBlock, copyStmt, List.getElem?_map, hs]
    exact defsOf_stmt hnd hmemCp hs' (List.mem_map.mpr ⟨d, hd, rfl⟩)

/-- Helper: a callee operand `o` mapped by `sigma` is immediate, an argument of the call, or a mapped non-param. -/
theorem sigma_cases' {ps : List (Nat × Ty)} {args : List Operand} {vals : List IdRun}
    (hl : ps.length = args.length) (o : Operand) :
    (∃ n w, o = .imm n w ∧ sigma ps args vals o = .imm n w) ∨
    (∃ x, o = .var x ∧ x ∈ ps.map (·.1) ∧ sigma ps args vals o ∈ args) ∨
    (∃ x, o = .var x ∧ x ∉ ps.map (·.1) ∧ sigma ps args vals o = .var (nu vals x)) := by
  cases o with
  | imm n w => exact .inl ⟨n, w, rfl, rfl⟩
  | var x =>
    simp only [sigma]
    cases hf : (ps.zip args).find? (·.1.1 == x) with
    | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hx : p.1.1 = x := by simpa using List.find?_some hf
      exact .inr (.inl ⟨x, rfl, hx ▸ List.mem_map_of_mem (List.of_mem_zip hmem).1,
        (List.of_mem_zip hmem).2⟩)
    | none =>
      refine .inr (.inr ⟨x, rfl, fun hx => ?_, rfl⟩)
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hmem : (ps[i], args[i]'(by omega)) ∈ ps.zip args := by
        have : (ps.zip args)[i]'(by simp; omega) = (ps[i], args[i]'(by omega)) := List.getElem_zip
        rw [← this]; exact List.getElem_mem _
      have := List.find?_eq_none.mp hf _ hmem
      simp at this

/-- Classify a `DomAt` / `phiUseOkE` variable in `f` as a def in `fraw f R`. -/
theorem caller_def_in_fraw {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) (hbd : runsSrcDisjoint R.blks = true)
    (hcnd : ∀ φ ∈ R.cphis, inDst R.vals φ.dst = false)
    {v : Nat} (hv_not_rs : v ∉ R.rsIds) :
    let D' := Steps.defsOf (fraw f R).skel
    (v ∈ f.params.map (·.1) → D'.find? v = some .param) ∧
    (∀ d, Steps.DefinedIn f.skel d v →
      (d ≠ R.b.id ∧ ((D'.find? v = some (.phi d)) ∨ ∃ j, D'.find? v = some (.stmt d j))) ∨
      (d = R.b.id ∧ ((D'.find? v = some (.phi R.b.id)) ∨ (∃ j < R.pre.length, D'.find? v = some (.stmt R.b.id j)) ∨
        (∃ j, D'.find? v = some (.stmt R.c j))))) := by
  intro D'
  obtain ⟨hDp, hDB, hDbp, hDpre, -, hDpost, -⟩ := hok.defsOf_full hbd hcnd
  refine ⟨fun hp => ?_, fun d ⟨blk, hblk, hdef⟩ => ?_⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    exact hDp p hp'
  · rw [skel_block?] at hblk
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp hblk
    have hBm := List.mem_of_find?_eq_some hB
    have hBid : B.id = d := by simpa using List.find?_some hB
    subst hBid
    by_cases hBb : B.id = R.b.id
    · have hBe : B = R.b := by
        have h1 := block_of_mem hok.hpf hBm
        have h2 := block_of_mem hok.hpf hok.mem
        rw [hBb] at h1; rw [h1] at h2; exact Option.some.inj h2
      subst hBe
      right
      refine ⟨rfl, ?_⟩
      rcases hdef with hph | ⟨s, hs, hd⟩
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
        exact .inl (hDbp φ hφ)
      · simp only [H.HBlock.skel, List.mem_map] at hs
        obtain ⟨s₀, hs₀, rfl⟩ := hs
        obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hd
        rw [hok.body] at hs₀
        rcases List.mem_append.mp hs₀ with hpre | hrest
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpre
          exact .inr (.inl ⟨j, hj, hDpre j _ (List.getElem?_eq_getElem hj) dd hdd⟩)
        · rcases List.mem_cons.mp hrest with rfl | hpost
          · exact absurd (List.mem_map_of_mem hdd) hv_not_rs
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpost
            exact .inr (.inr ⟨j, hDpost j _ (List.getElem?_eq_getElem hj) dd hdd⟩)
    · left
      refine ⟨hBb, ?_⟩
      rcases hdef with hph | ⟨s, hs, hd⟩
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
        exact .inl ((hDB B hBm hBb).1 φ hφ)
      · simp only [H.HBlock.skel, List.mem_map] at hs
        obtain ⟨s₀, hs₀, rfl⟩ := hs
        obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hd
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs₀
        exact .inr ⟨j, (hDB B hBm hBb).2 j _ (List.getElem?_eq_getElem hj) dd hdd⟩

/-- Transfer a callee operand `sigma g.params R.args R.vals o` in a copied block `cp` (at `nu R.blks p₀`)
    under any `T'` with `T'.euler = []` where `R.b.id` dominates `nu R.blks p₀` and `Tg`-ancestry lifts. -/
theorem copy_op_useOkE {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg T' : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) (hbd : runsSrcDisjoint R.blks = true)
    (hcnd : ∀ φ ∈ R.cphis, inDst R.vals φ.dst = false)
    (heuler : T'.euler = []) (hrb : (Tf.reach.find? R.b.id).isSome = true)
    {p₀ z₀ : Nat} {blk : HBlock} (hpz : (p₀, z₀) ∈ runPairs R.blks) (hgb : g.block? p₀ = some blk)
    (hblkr : (Tg.reach.find? p₀).isSome = true)
    (hanc_f : ∀ d, Tf.Anc d R.b.id → T'.anc d z₀ = true)
    (hanc_g : ∀ d, Tg.Anc d p₀ → d ≠ p₀ → (runMap R.blks d).isSome = true ∧ T'.anc (nu R.blks d) z₀ = true)
    {k : Nat} {o : Operand}
    (huok : Steps.useOkE (Steps.defsOf g.skel) Tg p₀ k o = true) :
    Steps.useOkE (Steps.defsOf (fraw f R).skel) T' z₀ k (sigma g.params R.args R.vals o) = true := by
  have hrm₀ := runMap_of_mem_runPairs hbd hpz
  have hnu₀ : nu R.blks p₀ = z₀ := by simp [nu, hrm₀]
  have hzge : nextBlock f ≤ z₀ := by
    have := nu_lo hok.bfresh (x := p₀) (by simp [hrm₀]); rwa [hnu₀] at this
  have hblt : R.b.id < nextBlock f := hok.lt_of_mem hok.mem
  obtain ⟨hDp, hDB, hDbp, hDpre, -, -, hDcp⟩ := hok.defsOf_full hbd hcnd
  rcases sigma_cases' hok.arity o with ⟨n, w, rfl, hsig⟩ | ⟨x, rfl, hxp, harg⟩ | ⟨x, rfl, hxnp, hsig⟩
  · rw [hsig]; rfl
  · -- `sigma` maps param `x` to `a ∈ R.args`
    set a := sigma g.params R.args R.vals (.var x)
    cases ha : a with
    | imm => rfl
    | var y =>
      have hya : .var y ∈ R.args := ha ▸ harg
      have hcs : R.b.body[R.pre.length]? = some ⟨R.rs, .base (.call R.n R.args)⟩ := by rw [hok.body]; simp
      have hdomy : Steps.DomAt f.skel Tf R.b.id R.pre.length y :=
        MemLeg.ops_domAtW hok.hpf (block_of_mem hok.hpf hok.mem) hrb hcs (.var y)
          (by simp [HInst.args, HInst.skel, Inst.args, hya]) y rfl
      have hynr := domAt_not_result hok.hpf hok.mem hok.body hdomy
      refine useOkE_of_anc heuler z₀ k (.var y) ?_
      rcases hdomy with hyp | ⟨blkf, hblkf, hph | ⟨j, hj, sf, hsf, hdy⟩⟩ | ⟨df, hne, hancdf, hdef⟩
      · left; exact (caller_def_in_fraw hok hbd hcnd hynr).1 hyp
      · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hblkf; cases hblkf
        obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
        exact .inr (.inl ⟨R.b.id, hDbp φ hφ, .inr ⟨by omega, hanc_f R.b.id .refl⟩⟩)
      · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hblkf; cases hblkf
        simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hsf
        obtain ⟨s₀, hs₀, rfl⟩ := hsf
        have hs₀' : R.pre[j]? = some s₀ := by
          rw [hok.body, List.getElem?_append_left (by omega)] at hs₀; exact hs₀
        obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hdy
        exact .inr (.inr ⟨R.b.id, j, hDpre j s₀ hs₀' dd hdd, .inr ⟨by omega, hanc_f R.b.id .refl⟩⟩)
      · rcases (caller_def_in_fraw hok hbd hcnd hynr).2 df hdef with ⟨_, hphi | ⟨j, hst⟩⟩ | ⟨rfl, -⟩
        · have hdlt : df < nextBlock f := by
            obtain ⟨bd, hbd', -⟩ := hdef
            rw [skel_block?] at hbd'
            obtain ⟨Bd, hBd, -⟩ := Option.map_eq_some_iff.mp hbd'
            have hid : Bd.id = df := by simpa using List.find?_some hBd
            exact hid ▸ hok.lt_of_mem (List.mem_of_find?_eq_some hBd)
          exact .inr (.inl ⟨df, hphi, .inr ⟨by omega, hanc_f df hancdf⟩⟩)
        · have hdlt : df < nextBlock f := by
            obtain ⟨bd, hbd', -⟩ := hdef
            rw [skel_block?] at hbd'
            obtain ⟨Bd, hBd, -⟩ := Option.map_eq_some_iff.mp hbd'
            have hid : Bd.id = df := by simpa using List.find?_some hBd
            exact hid ▸ hok.lt_of_mem (List.mem_of_find?_eq_some hBd)
          exact .inr (.inr ⟨df, j, hst, .inr ⟨by omega, hanc_f df hancdf⟩⟩)
        · exact absurd rfl hne
  · -- `sigma` maps non-param `x` to `.var (nu R.vals x)`
    rw [hsig]
    have hdomx : Steps.DomAt g.skel Tg p₀ k x :=
      Steps.useOkE_sound (hPreWith_ids hok.hpg) (hPreWith_valid hok.hpg) huok
    refine useOkE_of_anc heuler z₀ k (.var (nu R.vals x)) ?_
    rcases hdomx with hxp | ⟨blkg, hblkg, hph | ⟨j, hj, sg, hsg, hdx⟩⟩ | ⟨dg, hne, hancdg, blkg, hblkg, hdef⟩
    · exact absurd hxp hxnp
    · rw [skel_block?, hgb] at hblkg; cases hblkg
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
      exact .inr (.inl ⟨z₀, (hDcp p₀ z₀ blk hpz hgb).1 φ hφ, .inl rfl⟩)
    · rw [skel_block?, hgb] at hblkg; cases hblkg
      simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hsg
      obtain ⟨s₀, hs₀, rfl⟩ := hsg
      obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hdx
      exact .inr (.inr ⟨z₀, j, (hDcp p₀ z₀ blk hpz hgb).2 j s₀ hs₀ dd hdd, .inl ⟨rfl, hj⟩⟩)
    · obtain ⟨hdgm, hanc_dg⟩ := hanc_g dg hancdg hne
      obtain ⟨zd, hzd⟩ := Option.isSome_iff_exists.mp hdgm
      have hnuzd : nu R.blks dg = zd := by simp [nu, hzd]
      rw [skel_block?] at hblkg
      obtain ⟨Bg, hBg, rfl⟩ := Option.map_eq_some_iff.mp hblkg
      have hzd_ne : zd ≠ z₀ := fun he => hne (nu_inj hok.bfresh hdgm (by simp [hrm₀]) (hnuzd.trans (he.trans hnu₀.symm)))
      rw [hnuzd] at hanc_dg
      rcases hdef with hph | ⟨sg, hsg, hdx⟩
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
        exact .inr (.inl ⟨zd, (hDcp dg zd Bg (runPairs_of_runMap hzd) hBg).1 φ hφ, .inr ⟨hzd_ne, hanc_dg⟩⟩)
      · simp only [H.HBlock.skel, List.mem_map] at hsg
        obtain ⟨s₀, hs₀, rfl⟩ := hsg
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs₀
        obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hdx
        exact .inr (.inr ⟨zd, j, (hDcp dg zd Bg (runPairs_of_runMap hzd) hBg).2 j _ (List.getElem?_eq_getElem hj) dd hdd,
          .inr ⟨hzd_ne, hanc_dg⟩⟩)

/-- Same as `copy_op_useOkE` for `phiUseOkE` from predecessor `nu R.blks q₀` (used in copied block phis AND `R.cphis`). -/
theorem copy_op_phiUseOkE {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg T' : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) (hbd : runsSrcDisjoint R.blks = true)
    (hcnd : ∀ φ ∈ R.cphis, inDst R.vals φ.dst = false)
    (heuler : T'.euler = []) (hrb : (Tf.reach.find? R.b.id).isSome = true)
    {q₀ zq : Nat} (hqz : (q₀, zq) ∈ runPairs R.blks)
    (hanc_f : ∀ d, Tf.Anc d R.b.id → T'.anc d zq = true)
    (hanc_g : ∀ d, Tg.Anc d q₀ → (runMap R.blks d).isSome = true ∧ T'.anc (nu R.blks d) zq = true)
    {o : Operand} (hpuok : Steps.phiUseOkE (Steps.defsOf g.skel) Tg q₀ o = true) :
    Steps.phiUseOkE (Steps.defsOf (fraw f R).skel) T' zq (sigma g.params R.args R.vals o) = true := by
  obtain ⟨hDp, hDB, hDbp, hDpre, -, -, hDcp⟩ := hok.defsOf_full hbd hcnd
  rcases sigma_cases' hok.arity o with ⟨n, w, rfl, hsig⟩ | ⟨x, rfl, hxp, harg⟩ | ⟨x, rfl, hxnp, hsig⟩
  · rw [hsig]; rfl
  · set a := sigma g.params R.args R.vals (.var x)
    cases ha : a with
    | imm => rfl
    | var y =>
      have hya : .var y ∈ R.args := ha ▸ harg
      have hcs : R.b.body[R.pre.length]? = some ⟨R.rs, .base (.call R.n R.args)⟩ := by rw [hok.body]; simp
      have hdomy : Steps.DomAt f.skel Tf R.b.id R.pre.length y :=
        MemLeg.ops_domAtW hok.hpf (block_of_mem hok.hpf hok.mem) hrb hcs (.var y)
          (by simp [HInst.args, HInst.skel, Inst.args, hya]) y rfl
      have hynr := domAt_not_result hok.hpf hok.mem hok.body hdomy
      refine phiUseOkE_of_anc heuler zq (.var y) ?_
      rcases hdomy with hyp | ⟨blkf, hblkf, hph | ⟨j, hj, sf, hsf, hdy⟩⟩ | ⟨df, hne, hancdf, hdef⟩
      · left; exact (caller_def_in_fraw hok hbd hcnd hynr).1 hyp
      · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hblkf; cases hblkf
        obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
        exact .inr (.inl ⟨R.b.id, hDbp φ hφ, hanc_f R.b.id .refl⟩)
      · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hblkf; cases hblkf
        simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hsf
        obtain ⟨s₀, hs₀, rfl⟩ := hsf
        have hs₀' : R.pre[j]? = some s₀ := by
          rw [hok.body, List.getElem?_append_left (by omega)] at hs₀; exact hs₀
        obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hdy
        exact .inr (.inr ⟨R.b.id, j, hDpre j s₀ hs₀' dd hdd, hanc_f R.b.id .refl⟩)
      · rcases (caller_def_in_fraw hok hbd hcnd hynr).2 df hdef with ⟨_, hphi | ⟨j, hst⟩⟩ | ⟨rfl, -⟩
        · exact .inr (.inl ⟨df, hphi, hanc_f df hancdf⟩)
        · exact .inr (.inr ⟨df, j, hst, hanc_f df hancdf⟩)
        · exact absurd rfl hne
  · rw [hsig]
    have hdomx := Steps.phiUseOkE_sound_of_check (hPreWith_ids hok.hpg)
      (Steps.DomTree.valid_eulerCheck (hPreWith_valid hok.hpg)) hpuok
    refine phiUseOkE_of_anc heuler zq (.var (nu R.vals x)) ?_
    rcases hdomx with hxp | ⟨dg, hancdg, blkg, hblkg, hdef⟩
    · exact absurd hxp hxnp
    · obtain ⟨hdgm, hanc_dg⟩ := hanc_g dg hancdg
      obtain ⟨zd, hzd⟩ := Option.isSome_iff_exists.mp hdgm
      have hnuzd : nu R.blks dg = zd := by simp [nu, hzd]
      rw [hnuzd] at hanc_dg
      rw [skel_block?] at hblkg
      obtain ⟨Bg, hBg, rfl⟩ := Option.map_eq_some_iff.mp hblkg
      rcases hdef with hph | ⟨sg, hsg, hdx⟩
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
        exact .inr (.inl ⟨zd, (hDcp dg zd Bg (runPairs_of_runMap hzd) hBg).1 φ hφ, hanc_dg⟩)
      · simp only [H.HBlock.skel, List.mem_map] at hsg
        obtain ⟨s₀, hs₀, rfl⟩ := hsg
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs₀
        obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hdx
        exact .inr (.inr ⟨zd, j, (hDcp dg zd Bg (runPairs_of_runMap hzd) hBg).2 j _ (List.getElem?_eq_getElem hj) dd hdd,
          hanc_dg⟩)

theorem ancE_refl (T : Steps.DomTree) (b : Nat) : T.ancE b b = true := by
  unfold Steps.DomTree.ancE
  by_cases h : T.euler.isEmpty = true
  · rw [if_pos h]
    unfold Steps.DomTree.anc
    cases hsz : T.size <;> simp [Steps.DomTree.ancAux]
  · rw [if_neg h]; simp

/-- `phiUseOkE` of an operand returned by `blk.term = .base (.ret os)` at `q₀` in `g`:
    every operand of `blk.term` dominates the end of `blk`, so it passes `phiUseOkE` at `q₀`! -/
theorem phiUseOkE_of_useOkE_end {F : Func} {T : Steps.DomTree} {b k : Nat}
    {o : Operand} (hu : Steps.useOkE (Steps.defsOf F) T b k o = true) :
    Steps.phiUseOkE (Steps.defsOf F) T b o = true := by
  cases o with
  | imm => rfl
  | var v =>
    simp only [Steps.useOkE] at hu
    simp only [Steps.phiUseOkE]
    cases hD : (Steps.defsOf F).find? v with
    | none => simp [hD] at hu
    | some d =>
      simp only [hD] at hu ⊢
      cases d with
      | param => rfl
      | phi d' =>
        by_cases hdb : d' = b
        · subst hdb; exact ancE_refl T d'
        · have hne : (d' == b) = false := beq_false_of_ne hdb
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hu
          exact hu
      | stmt d' j =>
        by_cases hdb : d' = b
        · subst hdb; exact ancE_refl T d'
        · have hne : (d' == b) = false := beq_false_of_ne hdb
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hu
          exact hu

/-- Case 1 of `full_preserves_hPreWith`: `R.b.id` is NOT reachable from `e₀.id` in `f`. -/
theorem full_pres_case1 {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) (hbd : runsSrcDisjoint R.blks = true)
    (hrnd : R.returns.Nodup) (hcnd : ∀ φ ∈ R.cphis, inDst R.vals φ.dst = false)
    {e₀ : HBlock} (he₀ : f.blocks.head? = some e₀)
    (hunreach : ¬ ∃ bs, Steps.Path f.skel e₀.id R.b.id bs) :
    ∃ Tf', hPreWith (fraw f R).skel Tf' = true := by
  set F' := (fraw f R).skel
  have hcfg' : F'.cfgOk = true := full_cfgOk hok hbd hrnd
  have hvf := hPreWith_valid hok.hpf
  have hfnd := hPreWith_ids hok.hpf
  have hnd' : (F'.blocks.map (·.id)).Nodup := by
    rw [skel_blocks, List.map_map]
    simpa [H.HBlock.skel, Function.comp_def] using hok.blocks_nodup
  have he₀_ne_b : e₀.id ≠ R.b.id := fun he => hunreach ⟨[e₀.id], he ▸ .start⟩
  have hesk : f.skel.blocks.head? = some e₀.skel := skel_head f he₀
  have hesk' : F'.blocks.head? = some (R.fix e₀).skel := by
    show ((fraw f R).blocks.map H.HBlock.skel).head? = _
    rw [List.head?_map]
    show (R.blocks f).head?.map H.HBlock.skel = _
    rw [R.head_blocks f, he₀]
    simp [he₀_ne_b]
  obtain ⟨pe₀, hpe₀, hst⟩ := valid_step_facts hvf hesk
  have hpe₀' : Tf.post.find? e₀.id = some pe₀ := hpe₀
  let inR : Nat → Prop := fun x => ∃ bs, Steps.Path f.skel e₀.id x bs
  have hinR_ne_b : ∀ x, inR x → x ≠ R.b.id := fun x hx he => hunreach (he ▸ hx)
  have hinR_caller : ∀ x, inR x → ∃ B ∈ f.blocks, B.id = x ∧ B.id ≠ R.b.id := by
    intro x ⟨bs, hp⟩
    have hex : ∃ bk ∈ f.skel.blocks, bk.id = x := by
      cases hp with
      | start => exact ⟨e₀.skel, List.mem_of_mem_head? hesk, rfl⟩
      | edge _ hedge =>
        obtain ⟨blk, hblk, hsucc⟩ := hedge
        obtain ⟨_, _, _, _, hfblk⟩ := cfgOk_spec (hPreWith_cfgOk hok.hpf)
        exact ((hfblk blk (List.mem_of_find?_eq_some hblk)).1 x hsucc).2
    obtain ⟨bk, hbk, rfl⟩ := hex
    rw [skel_blocks, List.mem_map] at hbk
    obtain ⟨B, hB, rfl⟩ := hbk
    exact ⟨B, hB, rfl, hinR_ne_b B.id ⟨bs, hp⟩⟩
  have hinR_mem' : ∀ x, inR x → ∃ bk ∈ F'.blocks, bk.id = x := by
    intro x hx
    obtain ⟨B, hB, rfl, hne⟩ := hinR_caller x hx
    exact ⟨(R.fix B).skel, List.mem_map_of_mem (hok.mem_blocks_iff.mpr (.inl ⟨B, hB, hne, rfl⟩)), rfl⟩
  have hclosed : ∀ u v, inR u → Tf.idom.find? u = some v → inR v := by
    intro u v ⟨bs, hp⟩ huv
    obtain ⟨bs', hp', -⟩ := path_prefix hp (Steps.DomTree.dominates hvf hesk hp (.step huv .refl))
    exact ⟨bs', hp'⟩
  have hvalid := mkDomTree_valid hesk' hnd' inR (fun x => Tf.idom.find? x)
    (fun x => (Tf.post.find? x).getD 0) ⟨[e₀.id], .start⟩ (Steps.DomTree.valid_entry_core hvf hesk).2
    (fun blk hblk hrb hne => by
      obtain ⟨B, hB, hid, -⟩ := hinR_caller blk.id hrb
      have hrt : (Tf.reach.find? B.skel.id).isSome = true := by
        show (Tf.reach.find? B.id).isSome = true
        rw [hid]; exact path_reach hvf hesk hrb.choose_spec
      have hne' : B.skel.id ≠ e₀.skel.id := by
        show B.id ≠ e₀.id
        rw [hid]; exact hne
      obtain ⟨d, kb, kd, hidd, hkb, hkd, -, hdm, hlt, hle⟩ :=
        hst B.skel (List.mem_map_of_mem hB) hrt hne'
      have hidd' : Tf.idom.find? blk.id = some d := by rw [← hid]; exact hidd
      have hkb' : Tf.post.find? blk.id = some kb := by rw [← hid]; exact hkb
      have hdr := hclosed blk.id d hrb hidd'
      exact ⟨d, hidd', hinR_mem' d hdr, hdr, by simp [hkb', hkd, hlt],
        by show (Tf.post.find? d).getD 0 ≤ (Tf.post.find? e₀.id).getD 0; simp [hkd, hpe₀', hle]⟩)
    (fun blk hblk hrb b hb => by
      obtain ⟨B, hB, hid, hBne⟩ := hinR_caller blk.id hrb
      have hblk_eq : blk = (R.fix B).skel := by
        have h1 := Steps.block?_of_mem hnd' hblk
        have h2 := Steps.block?_of_mem hnd'
          (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inl ⟨B, hB, hBne, rfl⟩)))
        have hid2 : (R.fix B).skel.id = blk.id := hid
        rw [hid2] at h2
        rw [h1] at h2; exact Option.some.inj h2
      subst hblk_eq
      have hb' : b ∈ B.skel.term.succs := by
        simpa [H.HBlock.skel, Raw.fix, fixBlock, skel_succs, mapOps_succs] using hb
      have hrbB : inR B.id := hrb
      have hedge : Steps.Edge f.skel B.id b := ⟨B.skel, Steps.block?_of_mem hfnd (List.mem_map_of_mem hB), hb'⟩
      have hrb' : inR b := ⟨b :: hrbB.choose, .edge hrbB.choose_spec hedge⟩
      refine ⟨hinR_mem' b hrb', hrb', ?_⟩
      by_cases hbe : b = e₀.id
      · exact .inl hbe
      · right
        have hrt := path_reach hvf hesk hrbB.choose_spec
        obtain ⟨d, hidd, hanc⟩ := Steps.DomTree.valid_edge_ne hvf hesk hrt hedge hbe
        refine ⟨d, hidd, .inr (anc_lift hclosed (fun u v hu huv => ?_) hanc hrbB)⟩
        rw [mkDomTree_idom hnd']; simp [hinR_mem' u hu, hu, huv])
  set T' := mkDomTree F' inR (fun x => Tf.idom.find? x) (fun x => (Tf.post.find? x).getD 0)
    ((Tf.post.find? (R.fix e₀).skel.id).getD 0)
  have hanc_lift : ∀ {d x}, Tf.Anc d x → inR x → T'.anc d x = true := fun {d x} ha hx =>
    hvalid.2 (anc_lift hclosed (fun u v hu huv => by rw [mkDomTree_idom hnd']; simp [hinR_mem' u hu, hu, huv]) ha hx)
      (hinR_mem' x hx) hx
  -- No reachable block in `inR` has `Tf.Anc R.b.id x` (else `R.b.id ∈ bs`, contradicting `hunreach`)
  have hnot_anc_b : ∀ {x}, inR x → ¬ Tf.Anc R.b.id x := fun {x} ⟨bs, hp⟩ ha => by
    obtain ⟨bs', hp', -⟩ := path_prefix hp (Steps.DomTree.dominates hvf hesk hp ha)
    exact hunreach ⟨bs', hp'⟩
  -- Hence no value defined in `R.b` (in particular no `r ∈ R.rsIds`) is used in `inR`!
  obtain ⟨hDp, hDB, -, -, -, -, -⟩ := hok.defsOf_full hbd hcnd
  have hssa' : Steps.ssa F' T' = true := by
    refine ssa_intro (hok.defList_nodup hbd hcnd) rfl fun blk hblk hrb' => ?_
    have hrb : inR blk.id := ((mkDomTree_reach hnd' ..).mp hrb').2
    obtain ⟨B, hB, hid, hBne⟩ := hinR_caller blk.id hrb
    have hblk_eq : blk = (R.fix B).skel := by
      have h1 := Steps.block?_of_mem hnd' hblk
      have h2 := Steps.block?_of_mem hnd'
        (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inl ⟨B, hB, hBne, rfl⟩)))
      have hid2 : (R.fix B).skel.id = blk.id := hid
      rw [hid2] at h2
      rw [h1] at h2; exact Option.some.inj h2
    subst hblk_eq
    have hrbB : inR B.id := hrb
    have hrtB : (Tf.reach.find? B.id).isSome = true := path_reach hvf hesk hrbB.choose_spec
    obtain ⟨hphB, hbdB, htmB⟩ := Steps.ssa_block (hPreWith_ssa hok.hpf) (List.mem_map_of_mem hB) hrtB
    have hsub_use : ∀ {k : Nat} {o : Operand}, Steps.useOkE (Steps.defsOf f.skel) Tf B.id k o = true →
        Steps.useOkE (Steps.defsOf F') T' B.id k (R.sub o) = true := by
      intro k o huo
      cases o with
      | imm => rfl
      | var v =>
        have hdom := Steps.useOkE_sound hfnd hvf huo
        have hvnr : v ∉ R.rsIds := by
          intro hvr
          rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, -, s, hs, hv⟩⟩ | ⟨d, -, ha, bk, hbk, hdef⟩
          · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
            exact (call_unique hok.hpf hok.mem hok.body).2.1 p hp' hvr
          · rw [skel_block?, block_of_mem hok.hpf hB] at hbk; cases hbk
            obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
            exact (call_unique hok.hpf hok.mem hok.body).2.2.1 B hB φ hφ hvr
          · rw [skel_block?, block_of_mem hok.hpf hB] at hbk; cases hbk
            simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs
            obtain ⟨s₀, hs₀, rfl⟩ := hs
            obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
            exact (call_unique hok.hpf hok.mem hok.body).2.2.2.1 B hB hBne s₀ (List.mem_of_getElem? hs₀) dd hdd hvr
          · rw [skel_block?] at hbk
            obtain ⟨Bd, hBd, rfl⟩ := Option.map_eq_some_iff.mp hbk
            have hBdm := List.mem_of_find?_eq_some hBd
            have hBdid : Bd.id = d := by simpa using List.find?_some hBd
            by_cases hdb : d = R.b.id
            · exact hnot_anc_b hrbB (hdb ▸ ha)
            · rcases hdef with hph | ⟨s, hs, hv⟩
              · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                exact (call_unique hok.hpf hok.mem hok.body).2.2.1 Bd hBdm φ hφ hvr
              · simp only [H.HBlock.skel, List.mem_map] at hs
                obtain ⟨s₀, hs₀, rfl⟩ := hs
                obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                exact (call_unique hok.hpf hok.mem hok.body).2.2.2.1 Bd hBdm (hBdid.symm ▸ hdb) s₀ hs₀ dd hdd hvr
        rw [show R.sub (.var v) = .var v from subst_var_other hvnr]
        refine useOkE_of_anc rfl B.id k (.var v) ?_
        rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, hj, s, hs, hv⟩⟩ | ⟨d, hne, ha, hdef⟩
        · exact .inl ((caller_def_in_fraw hok hbd hcnd hvnr).1 hp)
        · rw [skel_block?, block_of_mem hok.hpf hB] at hbk; cases hbk
          obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
          exact .inr (.inl ⟨B.id, (hDB B hB hBne).1 φ hφ, .inl rfl⟩)
        · rw [skel_block?, block_of_mem hok.hpf hB] at hbk; cases hbk
          simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs
          obtain ⟨s₀, hs₀, rfl⟩ := hs
          obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
          exact .inr (.inr ⟨B.id, j, (hDB B hB hBne).2 j s₀ hs₀ dd hdd, .inl ⟨rfl, hj⟩⟩)
        · rcases (caller_def_in_fraw hok hbd hcnd hvnr).2 d hdef with ⟨_, hphi | ⟨j, hst⟩⟩ | ⟨rfl, -⟩
          · exact .inr (.inl ⟨d, hphi, .inr ⟨hne, hanc_lift ha hrbB⟩⟩)
          · exact .inr (.inr ⟨d, j, hst, .inr ⟨hne, hanc_lift ha hrbB⟩⟩)
          · exact absurd ha (hnot_anc_b hrbB)
    refine ⟨fun phi hφ op hop hrop' => ?_, fun k s hs o ho => ?_, fun o ho => ?_⟩
    · have hrop : inR op.2 := ((mkDomTree_reach hnd' ..).mp hrop').2
      have hop_ne_c : op.2 ≠ R.c := by
        obtain ⟨Bp, hBp, hidp, -⟩ := hinR_caller op.2 hrop
        have := hok.lt_of_mem hBp; have := hok.cfresh.1; omega
      simp only [H.HBlock.skel, Raw.fix, fixBlock] at hφ
      obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
      have ⟨φ₁, hφ₁, op₀, hop₀, hop1, hop2⟩ : ∃ φ₁ ∈ B.phis, ∃ op₀ ∈ φ₁.incoming,
          op.1 = R.sub op₀.1 ∧ op.2 = op₀.2 := by
        by_cases hsucc : R.b.term.succs.contains B.id = true
        · simp only [hsucc, ↓reduceIte, List.mem_map] at hφ₀
          obtain ⟨φ₁, hφ₁, rfl⟩ := hφ₀
          simp only [mapPhi, retarget, List.mem_map] at hop
          obtain ⟨⟨o₁, q₁⟩, ⟨⟨o₂, q₂⟩, hq₂, hret⟩, rfl⟩ := hop
          simp only [Prod.mk.injEq] at hret
          obtain ⟨rfl, rfl⟩ := hret
          by_cases hqb : q₂ = R.b.id
          · simp [hqb] at hop_ne_c
          · simp only [show (q₂ == R.b.id) = false by simpa using hqb, Bool.false_eq_true, ↓reduceIte]
            exact ⟨φ₁, hφ₁, (o₂, q₂), hq₂, rfl, rfl⟩
        · simp only [hsucc, Bool.false_eq_true, ↓reduceIte] at hφ₀
          simp only [mapPhi, List.mem_map] at hop
          obtain ⟨op₀, hop₀, rfl⟩ := hop
          exact ⟨φ₀, hφ₀, op₀, hop₀, rfl, rfl⟩
      rw [hop1, hop2]
      have hrop₀ : inR op₀.2 := hop2 ▸ hrop
      have hrtP : (Tf.reach.find? op₀.2).isSome = true := path_reach hvf hesk hrop₀.choose_spec
      have hpuo := hphB φ₁ hφ₁ op₀ hop₀ hrtP
      cases ho1 : op₀.1 with
      | imm => rfl
      | var v =>
        rw [ho1] at hpuo
        have hdom := Steps.phiUseOkE_sound_of_check hfnd (Steps.DomTree.valid_eulerCheck hvf) hpuo
        have hvnr : v ∉ R.rsIds := by
          intro hvr
          rcases hdom with hp | ⟨d, ha, bk, hbk, hdef⟩
          · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
            exact (call_unique hok.hpf hok.mem hok.body).2.1 p hp' hvr
          · rw [skel_block?] at hbk
            obtain ⟨Bd, hBd, rfl⟩ := Option.map_eq_some_iff.mp hbk
            have hBdm := List.mem_of_find?_eq_some hBd
            have hBdid : Bd.id = d := by simpa using List.find?_some hBd
            by_cases hdb : d = R.b.id
            · exact hnot_anc_b (hop2 ▸ hrop) (hdb ▸ ha)
            · rcases hdef with hph | ⟨s, hs, hv⟩
              · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                exact (call_unique hok.hpf hok.mem hok.body).2.2.1 Bd hBdm φ hφ hvr
              · simp only [H.HBlock.skel, List.mem_map] at hs
                obtain ⟨s₀, hs₀, rfl⟩ := hs
                obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                exact (call_unique hok.hpf hok.mem hok.body).2.2.2.1 Bd hBdm (hBdid.symm ▸ hdb) s₀ hs₀ dd hdd hvr
        rw [show R.sub (.var v) = .var v from subst_var_other hvnr]
        refine phiUseOkE_of_anc rfl op₀.2 (.var v) ?_
        rcases hdom with hp | ⟨d, ha, hdef⟩
        · exact .inl ((caller_def_in_fraw hok hbd hcnd hvnr).1 hp)
        · rcases (caller_def_in_fraw hok hbd hcnd hvnr).2 d hdef with ⟨_, hphi | ⟨j, hst⟩⟩ | ⟨rfl, -⟩
          · exact .inr (.inl ⟨d, hphi, hanc_lift ha (hop2 ▸ hrop)⟩)
          · exact .inr (.inr ⟨d, j, hst, hanc_lift ha (hop2 ▸ hrop)⟩)
          · exact absurd ha (hnot_anc_b (hop2 ▸ hrop))
    · simp only [H.HBlock.skel, Raw.fix, fixBlock, List.getElem?_map, Option.map_eq_some_iff] at hs
      obtain ⟨s₀, ⟨s₁, hs₁, rfl⟩, rfl⟩ := hs
      simp only [HStmt.mapOps, HInst.skel_args_mapOps, List.mem_map] at ho
      obtain ⟨o₀, ho₀, rfl⟩ := ho
      exact hsub_use (hbdB k ⟨s₁.dsts, s₁.inst.skel⟩ (by simp [H.HBlock.skel, List.getElem?_map, hs₁]) o₀ ho₀)
    · simp only [H.HBlock.skel, Raw.fix, fixBlock, HTerm.skel_args_mapOps, List.mem_map] at ho
      obtain ⟨o₀, ho₀, rfl⟩ := ho
      have hlen : (R.fix B).skel.body.length = B.skel.body.length := by
        simp [H.HBlock.skel, Raw.fix, fixBlock]
      rw [hlen]
      exact hsub_use (htmB o₀ ho₀)
  exact ⟨T', by simp [hPreWith_eq, hcfg', hvalid.1, hssa']⟩

/-- Shared SSA check for any reachable copied block `cp` in Cases 2 and 3. -/
theorem copy_block_ssa_all {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg T' : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) (hbd : runsSrcDisjoint R.blks = true)
    (hcnd : ∀ φ ∈ R.cphis, inDst R.vals φ.dst = false)
    (heuler : T'.euler = []) (hrb : (Tf.reach.find? R.b.id).isSome = true)
    {p₀ z₀ : Nat} {blk : HBlock} (hpz : (p₀, z₀) ∈ runPairs R.blks) (hgb : g.block? p₀ = some blk)
    (hcok : copyOk g.params R.vals R.blks R.cont R.returns blk = true)
    (hblkr : (Tg.reach.find? p₀).isSome = true)
    (hanc_f : ∀ u z, (u, z) ∈ runPairs R.blks → (T'.reach.find? z).isSome = true →
      ∀ d, Tf.Anc d R.b.id → T'.anc d z = true)
    (hanc_g : ∀ u z, (u, z) ∈ runPairs R.blks → (T'.reach.find? z).isSome = true →
      (Tg.reach.find? u).isSome = true ∧
      ∀ d, Tg.Anc d u → (runMap R.blks d).isSome = true ∧ T'.anc (nu R.blks d) z = true)
    (hzr : (T'.reach.find? z₀).isSome = true) :
    let cp := copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c z₀ blk
    (∀ phi ∈ cp.skel.phis, ∀ op ∈ phi.incoming, (T'.reach.find? op.2).isSome = true →
      Steps.phiUseOkE (Steps.defsOf (fraw f R).skel) T' op.2 op.1 = true) ∧
    (∀ k s, cp.skel.body[k]? = some s → ∀ o ∈ s.inst.args,
      Steps.useOkE (Steps.defsOf (fraw f R).skel) T' cp.skel.id k o = true) ∧
    (∀ o ∈ cp.skel.term.args,
      Steps.useOkE (Steps.defsOf (fraw f R).skel) T' cp.skel.id cp.skel.body.length o = true) := by
  intro cp
  have hblkm : blk ∈ g.blocks := List.mem_of_find?_eq_some hgb
  have hblkid : blk.id = p₀ := by simpa using List.find?_some hgb
  obtain ⟨hphg, hbdg, htmg⟩ := Steps.ssa_block (hPreWith_ssa hok.hpg) (List.mem_map_of_mem hblkm)
    (by simpa [H.HBlock.skel, hblkid] using hblkr)
  refine ⟨fun phi hφ op hop hrop => ?_, fun k s hs o ho => ?_, fun o ho => ?_⟩
  · simp only [cp, H.HBlock.skel, copyBlock, List.mem_map] at hφ
    obtain ⟨φ₀, hφ₀, rfl⟩ := hφ
    simp only [copyPhi, List.mem_map] at hop
    obtain ⟨⟨o₀, q₀⟩, hq₀, rfl⟩ := hop
    have hqm : (runMap R.blks q₀).isSome = true := ((copyOk_spec hcok).1 φ₀ hφ₀).2 (o₀, q₀) hq₀ |>.2
    obtain ⟨zq, hzq⟩ := Option.isSome_iff_exists.mp hqm
    have hnuq : nu R.blks q₀ = zq := by simp [nu, hzq]
    have hqz : (q₀, zq) ∈ runPairs R.blks := runPairs_of_runMap hzq
    simp only [hnuq] at hrop ⊢
    obtain ⟨hqr, hgq⟩ := hanc_g q₀ zq hqz hrop
    exact copy_op_phiUseOkE hok hbd hcnd heuler hrb hqz (hanc_f q₀ zq hqz hrop) hgq
      (hphg φ₀ hφ₀ (o₀, q₀) hq₀ hqr)
  · simp only [cp, H.HBlock.skel, copyBlock, copyStmt, List.getElem?_map, Option.map_eq_some_iff] at hs ⊢
    obtain ⟨s₁, ⟨s₀, hs₀, rfl⟩, rfl⟩ := hs
    simp only [HInst.skel_args_mapOps, List.mem_map] at ho
    obtain ⟨o₀, ho₀, rfl⟩ := ho
    have hu := hbdg k ⟨s₀.dsts, s₀.inst.skel⟩ (by simp [List.getElem?_map, hs₀]) o₀ ho₀
    simp only [H.HBlock.skel, hblkid] at hu
    exact copy_op_useOkE hok hbd hcnd heuler hrb hpz hgb hblkr (hanc_f p₀ z₀ hpz hzr)
      (fun d ha _ => (hanc_g p₀ z₀ hpz hzr).2 d ha) hu
  · simp only [cp, H.HBlock.skel, copyBlock] at ho ⊢
    have hlen : (blk.body.map (copyStmt (sigma g.params R.args R.vals) (nu R.vals))).length = blk.body.length :=
      List.length_map _
    simp only [List.length_map, hlen]
    cases hterm : blk.term with
    | base t =>
      cases t with
      | ret os =>
        simp [hterm, copyTerm, HTerm.skel, Term.args] at ho
      | _ =>
        have hargs : (copyTerm (sigma g.params R.args R.vals) (nu R.blks) R.c blk.term).skel.args =
            blk.term.skel.args.map (sigma g.params R.args R.vals) := by
          rw [hterm]; simp [copyTerm, HTerm.skel_args_relabel, HTerm.skel_args_mapOps]
        rw [hargs, List.mem_map] at ho
        obtain ⟨o₀, ho₀, rfl⟩ := ho
        have hu := htmg o₀ ho₀
        simp only [hblkid, List.length_map] at hu
        exact copy_op_useOkE hok hbd hcnd heuler hrb hpz hgb hblkr (hanc_f p₀ z₀ hpz hzr)
          (fun d ha _ => (hanc_g p₀ z₀ hpz hzr).2 d ha) hu
    | _ =>
      have hargs : (copyTerm (sigma g.params R.args R.vals) (nu R.blks) R.c blk.term).skel.args =
          blk.term.skel.args.map (sigma g.params R.args R.vals) := by
        rw [hterm]; simp [copyTerm, HTerm.skel_args_relabel, HTerm.skel_args_mapOps]
      rw [hargs, List.mem_map] at ho
      obtain ⟨o₀, ho₀, rfl⟩ := ho
      have hu := htmg o₀ ho₀
      simp only [hblkid, List.length_map] at hu
      exact copy_op_useOkE hok hbd hcnd heuler hrb hpz hgb hblkr (hanc_f p₀ z₀ hpz hzr)
        (fun d ha _ => (hanc_g p₀ z₀ hpz hzr).2 d ha) hu

/-- Helper: every block reachable from `eg₀` in `g` is copied (`(runMap R.blks u).isSome = true`)
    and lies in `g.blocks` and `Tg.reach`. -/
theorem callee_path_copied {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) {eg₀ : HBlock} (heg₀ : g.blocks.head? = some eg₀)
    {u : Nat} {bs : List Nat} (hp : Steps.Path g.skel eg₀.id u bs) :
    (runMap R.blks u).isSome = true ∧ (Tg.reach.find? u).isSome = true ∧
      ∃ blk ∈ g.blocks, blk.id = u := by
  have hvg := hPreWith_valid hok.hpg
  have hge := skel_head g heg₀
  induction hp with
  | start =>
    obtain ⟨eg', heg', hE⟩ := hok.entry
    rw [heg₀] at heg'; cases heg'
    exact ⟨by simp [hE], (Steps.DomTree.valid_entry_core hvg hge).1,
      eg₀, List.mem_of_mem_head? heg₀, rfl⟩
  | @edge p b bs hpath hedge ih =>
    obtain ⟨hpm, hpr, blk, hblkm, hblkid⟩ := ih
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hpm
    obtain ⟨_, -, blk', hgb', hcok', -⟩ := forall₂_left_mem hok.copies (runPairs_of_runMap hz)
    obtain ⟨bk, hbk, hsucc⟩ := hedge
    rw [skel_block?, hgb'] at hbk; cases hbk
    have hbm := (copyOk_spec hcok').2.2.2.1 b (by simpa [H.HBlock.skel, skel_succs] using hsucc)
    have hbr := (Steps.DomTree.valid_edge_core hvg hpr ⟨blk'.skel, by rw [skel_block?, hgb']; rfl, hsucc⟩).1
    obtain ⟨_, _, _, _, hgblk⟩ := cfgOk_spec (hPreWith_cfgOk hok.hpg)
    obtain ⟨bt, hbt, hbtid⟩ := ((hgblk blk'.skel (List.mem_map_of_mem (List.mem_of_find?_eq_some hgb'))).1 b hsucc).2
    rw [skel_blocks, List.mem_map] at hbt
    obtain ⟨Bt, hBt, rfl⟩ := hbt
    exact ⟨hbm, hbr, Bt, hBt, hbtid⟩

/-- Case 2 of `full_preserves_hPreWith`: `R.b.id` IS reachable from `e₀.id`,
    and NO returning block of `g` is reachable from `eg₀.id`. -/
theorem full_pres_case2 {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) (hbd : runsSrcDisjoint R.blks = true)
    (hrnd : R.returns.Nodup) (hcnd : ∀ φ ∈ R.cphis, inDst R.vals φ.dst = false)
    {e₀ eg₀ : HBlock} (he₀ : f.blocks.head? = some e₀)
    (heg₀ : g.blocks.head? = some eg₀)
    (hreach_b : ∃ bs, Steps.Path f.skel e₀.id R.b.id bs)
    (hno_ret : ∀ u ∈ R.returns, ¬ ∃ bs, Steps.Path g.skel eg₀.id u bs) :
    ∃ Tf', hPreWith (fraw f R).skel Tf' = true := by
  classical
  set F' := (fraw f R).skel
  have hcfg' : F'.cfgOk = true := full_cfgOk hok hbd hrnd
  have hvf := hPreWith_valid hok.hpf
  have hvg := hPreWith_valid hok.hpg
  have hfnd := hPreWith_ids hok.hpf
  have hgnd := hPreWith_ids hok.hpg
  have hnd' : (F'.blocks.map (·.id)).Nodup := by
    rw [skel_blocks, List.map_map]
    simpa [H.HBlock.skel, Function.comp_def] using hok.blocks_nodup
  have hesk : f.skel.blocks.head? = some e₀.skel := skel_head f he₀
  have hgesk : g.skel.blocks.head? = some eg₀.skel := skel_head g heg₀
  obtain ⟨pe₀, hpe₀, hstf⟩ := valid_step_facts hvf hesk
  obtain ⟨pge₀, hpge₀, hstg⟩ := valid_step_facts hvg hgesk
  have hpe₀' : Tf.post.find? e₀.id = some pe₀ := hpe₀
  have hpge₀' : Tg.post.find? eg₀.id = some pge₀ := hpge₀
  have hrb_f : (Tf.reach.find? R.b.id).isSome = true := path_reach hvf hesk hreach_b.choose_spec
  have hpb_ex : ∃ pb, Tf.post.find? R.b.id = some pb ∧ pb ≤ pe₀ := by
    by_cases hbe : R.b.id = e₀.id
    · exact ⟨pe₀, hbe ▸ hpe₀', Nat.le_refl _⟩
    · obtain ⟨_, kb, kd, -, hkb, -, -, -, hlt, hle⟩ := hstf R.b.skel (List.mem_map_of_mem hok.mem) hrb_f hbe
      exact ⟨kb, hkb, by omega⟩
  obtain ⟨pb, hpb, hpb_le⟩ := hpb_ex
  let M := pge₀ + 2
  -- Reachable sets: `Af` (caller blocks avoiding outgoing edges of `R.b`) and `Rg` (callee reachable from `eg₀`)
  let Af : Nat → Prop := fun x => ∃ bs, Steps.Path f.skel e₀.id x bs ∧ ∀ z ∈ bs.tail, z ≠ R.b.id
  let Rg : Nat → Prop := fun u => ∃ bs, Steps.Path g.skel eg₀.id u bs
  have hAf_caller : ∀ x, Af x → ∃ B ∈ f.blocks, B.id = x := by
    intro x ⟨bs, hp, _⟩
    cases hp with
    | start => exact ⟨e₀, List.mem_of_mem_head? he₀, rfl⟩
    | edge _ hedge =>
      obtain ⟨blk, hblk, hsucc⟩ := hedge
      obtain ⟨_, _, _, _, hfblk⟩ := cfgOk_spec (hPreWith_cfgOk hok.hpf)
      obtain ⟨bt, hbt, hbtid⟩ := ((hfblk blk (List.mem_of_find?_eq_some hblk)).1 x hsucc).2
      rw [skel_blocks, List.mem_map] at hbt
      obtain ⟨Bt, hBt, rfl⟩ := hbt
      exact ⟨Bt, hBt, hbtid⟩
  have hAf_lt : ∀ x, Af x → x < nextBlock f := fun x hx => by
    obtain ⟨B, hB, rfl⟩ := hAf_caller x hx; exact hok.lt_of_mem hB
  have hAf_b : Af R.b.id := by
    -- Take the first occurrence of `R.b.id` on `hreach_b`!
    have go : ∀ {x : Nat} {bs : List Nat}, Steps.Path f.skel e₀.id x bs → R.b.id ∈ bs → Af R.b.id := by
      intro x bs hp
      induction hp with
      | start =>
        intro hm; simp only [List.mem_singleton] at hm
        exact ⟨[e₀.id], hm ▸ .start, fun _ h => nomatch h⟩
      | @edge p q bs hpath hedge ih =>
        intro hm
        by_cases hpin : R.b.id ∈ bs
        · exact ih hpin
        · rcases List.mem_cons.mp hm with rfl | hqbs
          · exact ⟨R.b.id :: bs, .edge hpath hedge, fun z hz he => hpin (he ▸ hz)⟩
          · exact absurd hqbs hpin
    exact go hreach_b.choose_spec (by obtain ⟨r, hr⟩ := path_head hreach_b.choose_spec; rw [hr]; exact List.mem_cons_self ..)
  have hAf_not_anc_b : ∀ {x}, Af x → x ≠ R.b.id → ¬ Tf.Anc R.b.id x := by
    intro x ⟨bs, hp, hav⟩ hne ha
    have hmem := Steps.DomTree.dominates hvf hesk hp ha
    obtain ⟨r, hr⟩ := path_head hp
    rw [hr] at hmem hav
    rcases List.mem_cons.mp hmem with he | htail
    · exact hne he.symm
    · exact hav R.b.id htail rfl
  have hAf_closed : ∀ u v, Af u → Tf.idom.find? u = some v → Af v := by
    intro u v ⟨bs, hp, hav⟩ huv
    have hv := Steps.DomTree.dominates hvf hesk hp (.step huv .refl)
    exact path_prefix_avoid hp hav hv
  have hRg_closed : ∀ u v, Rg u → Tg.idom.find? u = some v → Rg v := by
    intro u v ⟨bs, hp⟩ huv
    obtain ⟨bs', hp', -⟩ := path_prefix hp (Steps.DomTree.dominates hvg hgesk hp (.step huv .refl))
    exact ⟨bs', hp'⟩
  -- `inR`, `idomFn`, `postFn` for Case 2
  let inR : Nat → Prop := fun x => Af x ∨ ∃ u, Rg u ∧ x = nu R.blks u
  have hinR_disj : ∀ x u, Af x → Rg u → x ≠ nu R.blks u := by
    intro x u hxf hug he
    have h1 := hAf_lt x hxf
    have h2 := nu_lo hok.bfresh (callee_path_copied hok heg₀ hug.choose_spec).1
    omega
  have hinR_mem' : ∀ x, inR x → ∃ bk ∈ F'.blocks, bk.id = x := by
    intro x hx
    rcases hx with hxf | ⟨u, hug, rfl⟩
    · obtain ⟨B, hB, rfl⟩ := hAf_caller x hxf
      by_cases hBb : B.id = R.b.id
      · exact ⟨(R.fix R.b').skel, List.mem_map_of_mem (hok.mem_blocks_iff.mpr (.inr (.inl rfl))),
          by simp [H.HBlock.skel, Raw.fix, fixBlock, Raw.b', hBb]⟩
      · exact ⟨(R.fix B).skel, List.mem_map_of_mem (hok.mem_blocks_iff.mpr (.inl ⟨B, hB, hBb, rfl⟩)), rfl⟩
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (callee_path_copied hok heg₀ hug.choose_spec).1
      obtain ⟨cp, hcp, blk, -, -, rfl⟩ := forall₂_left_mem hok.copies (runPairs_of_runMap hz)
      exact ⟨_, List.mem_map_of_mem (hok.mem_blocks_iff.mpr (.inr (.inr (.inl hcp)))),
        by simp [H.HBlock.skel, copyBlock, nu, hz]⟩
  -- Inverse map on copied blocks: if `∃ u, Rg u ∧ x = nu R.blks u`, pick that unique `u`
  let idomFn : Nat → Option Nat := fun x =>
    if x < nextBlock f then Tf.idom.find? x
    else if h : ∃ u, Rg u ∧ x = nu R.blks u then
      let u := h.choose
      if u = eg₀.id then some R.b.id else (Tg.idom.find? u).map (nu R.blks)
    else none
  let postFn : Nat → Nat := fun x =>
    if x < nextBlock f then (Tf.post.find? x).getD 0 * M + M
    else if h : ∃ u, Rg u ∧ x = nu R.blks u then
      pb * M + 1 + (Tg.post.find? h.choose).getD 0
    else 0
  have hidom_caller : ∀ x, Af x → idomFn x = Tf.idom.find? x := fun x hx => by
    simp [idomFn, hAf_lt x hx]
  have hpost_caller : ∀ x, Af x → postFn x = (Tf.post.find? x).getD 0 * M + M := fun x hx => by
    simp [postFn, hAf_lt x hx]
  have huniq_u : ∀ {u₁ u₂}, Rg u₁ → Rg u₂ → nu R.blks u₁ = nu R.blks u₂ → u₁ = u₂ := fun h1 h2 he =>
    nu_inj hok.bfresh (callee_path_copied hok heg₀ h1.choose_spec).1
      (callee_path_copied hok heg₀ h2.choose_spec).1 he
  have hidom_copy : ∀ u, Rg u → idomFn (nu R.blks u) =
      if u = eg₀.id then some R.b.id else (Tg.idom.find? u).map (nu R.blks) := by
    intro u hu
    have hge := nu_lo hok.bfresh (callee_path_copied hok heg₀ hu.choose_spec).1
    have hnotlt : ¬ nu R.blks u < nextBlock f := by omega
    have hex : ∃ u', Rg u' ∧ nu R.blks u = nu R.blks u' := ⟨u, hu, rfl⟩
    dsimp only [idomFn]
    rw [if_neg hnotlt, dif_pos hex]
    have heq : hex.choose = u := huniq_u hex.choose_spec.1 hu hex.choose_spec.2.symm
    rw [heq]
  have hpost_copy : ∀ u, Rg u → postFn (nu R.blks u) = pb * M + 1 + (Tg.post.find? u).getD 0 := by
    intro u hu
    have hge := nu_lo hok.bfresh (callee_path_copied hok heg₀ hu.choose_spec).1
    have hnotlt : ¬ nu R.blks u < nextBlock f := by omega
    have hex : ∃ u', Rg u' ∧ nu R.blks u = nu R.blks u' := ⟨u, hu, rfl⟩
    dsimp only [postFn]
    rw [if_neg hnotlt, dif_pos hex]
    have heq : hex.choose = u := huniq_u hex.choose_spec.1 hu hex.choose_spec.2.symm
    rw [heq]
  let e' := if e₀.id == R.b.id then R.fix R.b' else R.fix e₀
  have hesk' : F'.blocks.head? = some e'.skel := by
    show ((fraw f R).blocks.map H.HBlock.skel).head? = _
    rw [List.head?_map]
    show (R.blocks f).head?.map H.HBlock.skel = _
    rw [R.head_blocks f, he₀]; rfl
  have he'id : e'.skel.id = e₀.id := by
    dsimp [e', H.HBlock.skel]
    by_cases h : e₀.id = R.b.id
    · simp [h, Raw.fix, fixBlock, Raw.b']
    · simp [h, Raw.fix, fixBlock]
  have hAf_e₀ : Af e₀.id := ⟨[e₀.id], .start, fun _ h => nomatch h⟩
  have hpost_e' : postFn e'.skel.id = pe₀ * M + M := by
    rw [he'id, hpost_caller e₀.id hAf_e₀, hpe₀']; rfl
  -- Validate `T'`
  have hvalid := mkDomTree_valid hesk' hnd' inR idomFn postFn
    (.inl (he'id.symm ▸ hAf_e₀))
    (by rw [he'id, hidom_caller e₀.id hAf_e₀]; exact (Steps.DomTree.valid_entry_core hvf hesk).2)
    (fun blk hblk hrb hne => by
      rw [he'id] at hne
      rcases hrb with hxf | ⟨u, hug, hbu⟩
      · obtain ⟨B, hB, hid⟩ := hAf_caller blk.id hxf
        have hrt : (Tf.reach.find? B.skel.id).isSome = true := by
          show (Tf.reach.find? B.id).isSome = true
          rw [hid]; exact path_reach hvf hesk hxf.choose_spec.1
        obtain ⟨d, kb, kd, hidd, hkb, hkd, -, -, hlt, hle⟩ :=
          hstf B.skel (List.mem_map_of_mem hB) hrt (by show B.id ≠ e₀.id; rw [hid]; exact hne)
        have hidd' : Tf.idom.find? blk.id = some d := by rw [← hid]; exact hidd
        have hkb' : Tf.post.find? blk.id = some kb := by rw [← hid]; exact hkb
        have hdr := hAf_closed blk.id d hxf hidd'
        refine ⟨d, by rw [hidom_caller blk.id hxf]; exact hidd', hinR_mem' d (.inl hdr), .inl hdr, ?_, ?_⟩
        · rw [hpost_caller blk.id hxf, hpost_caller d hdr, hkb', hkd]
          simp only [Option.getD_some]; exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlt (by omega)) M
        · rw [hpost_caller d hdr, hpost_e', hkd]
          simp only [Option.getD_some]; exact Nat.add_le_add_right (Nat.mul_le_mul_right M hle) M
      · rw [hbu]
        by_cases hue : u = eg₀.id
        · subst hue
          refine ⟨R.b.id, by rw [hidom_copy eg₀.id hug]; simp, hinR_mem' R.b.id (.inl hAf_b), .inl hAf_b, ?_, ?_⟩
          · rw [hpost_copy eg₀.id hug, hpost_caller R.b.id hAf_b, hpge₀', hpb]
            simp only [Option.getD_some, M]; omega
          · rw [hpost_caller R.b.id hAf_b, hpost_e', hpb]
            simp only [Option.getD_some]; exact Nat.add_le_add_right (Nat.mul_le_mul_right M hpb_le) M
        · obtain ⟨_, hgur, blkg, hblkgm, hblkgid⟩ := callee_path_copied hok heg₀ hug.choose_spec
          obtain ⟨d, kb, kd, hidd, hkb, hkd, -, -, hlt, hle⟩ :=
            hstg blkg.skel (List.mem_map_of_mem hblkgm) (by show (Tg.reach.find? blkg.id).isSome = true; rw [hblkgid]; exact hgur)
              (by show blkg.id ≠ eg₀.id; rw [hblkgid]; exact hue)
          have hidd' : Tg.idom.find? u = some d := by rw [← hblkgid]; exact hidd
          have hkb' : Tg.post.find? u = some kb := by rw [← hblkgid]; exact hkb
          have hdr := hRg_closed u d hug hidd'
          refine ⟨nu R.blks d, by rw [hidom_copy u hug, if_neg hue, hidd']; rfl,
            hinR_mem' _ (.inr ⟨d, hdr, rfl⟩), .inr ⟨d, hdr, rfl⟩, ?_, ?_⟩
          · rw [hpost_copy u hug, hpost_copy d hdr, hkb', hkd]; simp only [Option.getD_some]; omega
          · rw [hpost_copy d hdr, hpost_e', hkd]; simp only [Option.getD_some, M]
            have : pb * (pge₀ + 2) ≤ pe₀ * (pge₀ + 2) := Nat.mul_le_mul_right _ hpb_le
            omega)
    (fun blk hblk hrb b hb => by
      rcases hrb with hxf | ⟨u, hug, hbu⟩
      · obtain ⟨B, hB, hid⟩ := hAf_caller blk.id hxf
        by_cases hBb : B.id = R.b.id
        · have hblk_eq : blk = (R.fix R.b').skel := by
            have h1 := Steps.block?_of_mem hnd' hblk
            have h2 := Steps.block?_of_mem hnd'
              (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inr (.inl rfl))))
            have hid2 : (R.fix R.b').skel.id = blk.id := by simp [H.HBlock.skel, Raw.fix, fixBlock, Raw.b', ← hBb, hid]
            rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
          subst hblk_eq
          simp only [H.HBlock.skel, Raw.fix, fixBlock, Raw.b', HTerm.mapOps, Term.mapOps,
            HTerm.skel, Term.succs, List.mem_singleton] at hb
          subst hb
          obtain ⟨eg', heg', hE⟩ := hok.entry
          rw [heg₀] at heg'; cases heg'
          have hnuE : R.E = nu R.blks eg₀.id := by simp [nu, hE]
          have hRgeg : Rg eg₀.id := ⟨[eg₀.id], .start⟩
          refine ⟨hinR_mem' _ (.inr ⟨eg₀.id, hRgeg, hnuE⟩), .inr ⟨eg₀.id, hRgeg, hnuE⟩, .inr ⟨R.b.id, ?_, .inr .refl⟩⟩
          rw [hnuE, hidom_copy eg₀.id hRgeg]; simp
        · have hblk_eq : blk = (R.fix B).skel := by
            have h1 := Steps.block?_of_mem hnd' hblk
            have h2 := Steps.block?_of_mem hnd'
              (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inl ⟨B, hB, hBb, rfl⟩)))
            have hid2 : (R.fix B).skel.id = blk.id := hid
            rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
          subst hblk_eq
          have hb' : b ∈ B.skel.term.succs := by
            simpa [H.HBlock.skel, Raw.fix, fixBlock, skel_succs, mapOps_succs] using hb
          have hxfB : Af B.id := hxf
          have hedge : Steps.Edge f.skel B.id b := ⟨B.skel, Steps.block?_of_mem hfnd (List.mem_map_of_mem hB), hb'⟩
          have hrb' : Af b := ⟨b :: hxfB.choose, .edge hxfB.choose_spec.1 hedge, fun z hz => by
            obtain ⟨r, hr⟩ := path_head hxfB.choose_spec.1
            rw [hr] at hz
            rcases List.mem_cons.mp hz with rfl | htl
            · exact hBb
            · exact hxfB.choose_spec.2 z (by rw [hr]; exact htl)⟩
          refine ⟨hinR_mem' b (.inl hrb'), .inl hrb', ?_⟩
          by_cases hbe : b = e'.skel.id
          · exact .inl hbe
          · right
            have hrt := path_reach hvf hesk hxfB.choose_spec.1
            have hbe' : b ≠ e₀.id := by rw [← he'id]; exact hbe
            obtain ⟨d, hidd, hanc⟩ := Steps.DomTree.valid_edge_ne hvf hesk hrt hedge hbe'
            refine ⟨d, by rw [hidom_caller b hrb']; exact hidd,
              .inr (anc_lift hAf_closed (fun u v hu huv => ?_) hanc hxfB)⟩
            have hru : inR u := .inl hu
            rw [mkDomTree_idom hnd']; simp [hinR_mem' u hru, hru, hidom_caller u hu, huv]
      · obtain ⟨hu_m, hgur, blkg, hblkgm, hblkgid⟩ := callee_path_copied hok heg₀ hug.choose_spec
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hu_m
        have hnuz : nu R.blks u = z := by simp [nu, hz]
        obtain ⟨cp, hcp, blk', hgb', hcok', rfl⟩ := forall₂_left_mem hok.copies (runPairs_of_runMap hz)
        have hblk_eq : blk = (copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c z blk').skel := by
          have h1 := Steps.block?_of_mem hnd' hblk
          have h2 := Steps.block?_of_mem hnd'
            (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inr (.inr (.inl hcp)))))
          have hid2 : (copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c z blk').skel.id = blk.id := by
            simp [H.HBlock.skel, copyBlock, ← hnuz, ← hbu]
          rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
        subst hblk_eq
        simp only [H.HBlock.skel, copyBlock, skel_succs, copyTerm_succs] at hb
        have hblkid' : blk'.id = u := by simpa using List.find?_some hgb'
        have hnotret : ∀ os, blk'.term ≠ .base (.ret os) := fun os hos =>
          hno_ret u (hblkid' ▸ ((copyOk_spec hcok').2.2.2.2 os hos).2) hug
        have hb_map : b ∈ blk'.term.succs.map (nu R.blks) := by
          cases hterm : blk'.term with
          | base t =>
            cases t with
            | ret os => exact absurd hterm (hnotret os)
            | _ => simpa [hterm] using hb
          | _ => simpa [hterm] using hb
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb_map
        have hedge : Steps.Edge g.skel u v := ⟨blk'.skel, by rw [skel_block?, hgb']; rfl,
          by simpa [H.HBlock.skel, skel_succs] using hv⟩
        have hrv : Rg v := ⟨v :: hug.choose, .edge hug.choose_spec hedge⟩
        refine ⟨hinR_mem' _ (.inr ⟨v, hrv, rfl⟩), .inr ⟨v, hrv, rfl⟩, ?_⟩
        obtain ⟨eg₁, heg₁, _, _, hgblk⟩ := cfgOk_spec (hPreWith_cfgOk hok.hpg)
        rw [hgesk] at heg₁; cases heg₁
        have hv_ne_eg : v ≠ eg₀.id :=
          ((hgblk blk'.skel (List.mem_map_of_mem (List.mem_of_find?_eq_some hgb'))).1 v
            (by simpa [H.HBlock.skel, skel_succs] using hv)).1
        obtain ⟨dg, hidg, hancg⟩ := Steps.DomTree.valid_edge_ne hvg hgesk hgur hedge hv_ne_eg
        right
        refine ⟨nu R.blks dg, by rw [hidom_copy v hrv, if_neg hv_ne_eg, hidg]; rfl, .inr ?_⟩
        rw [← hnuz]
        refine anc_lift_map hRg_closed (fun u' v' hu' huv' => ?_) hancg hug
        have hid_eg : Tg.idom.find? eg₀.id = none := (Steps.DomTree.valid_entry_core hvg hgesk).2
        have hu'_ne : u' ≠ eg₀.id := by intro he; subst he; rw [hid_eg] at huv'; cases huv'
        have hru' : inR (nu R.blks u') := .inr ⟨u', hu', rfl⟩
        rw [mkDomTree_idom hnd']
        simp [hinR_mem' _ hru', hru', hidom_copy u' hu', hu'_ne, huv'])
  set T' := mkDomTree F' inR idomFn postFn (postFn e'.skel.id)
  -- Ancestry lift helpers for Case 2
  have hanc_f_caller : ∀ {d x}, Tf.Anc d x → Af x → T'.Anc d x := fun {d x} ha hx =>
    anc_lift hAf_closed (fun u v hu huv => by
      have hru : inR u := .inl hu
      rw [mkDomTree_idom hnd']; simp [hinR_mem' u hru, hru, hidom_caller u hu, huv]) ha hx
  have hanc_g_copy : ∀ {d u}, Tg.Anc d u → Rg u → T'.Anc (nu R.blks d) (nu R.blks u) := fun {d u} ha hu =>
    anc_lift_map hRg_closed (fun u' v' hu' huv' => by
      have hid_eg : Tg.idom.find? eg₀.id = none := (Steps.DomTree.valid_entry_core hvg hgesk).2
      have hu'_ne : u' ≠ eg₀.id := by intro he; subst he; rw [hid_eg] at huv'; cases huv'
      have hru' : inR (nu R.blks u') := .inr ⟨u', hu', rfl⟩
      rw [mkDomTree_idom hnd']
      simp [hinR_mem' _ hru', hru', hidom_copy u' hu', hu'_ne, huv']) ha hu
  have hanc_b_copy : ∀ {u}, Rg u → T'.Anc R.b.id (nu R.blks u) := fun {u} hu => by
    obtain ⟨_, hgur, blkg, hblkgm, hblkgid⟩ := callee_path_copied hok heg₀ hu.choose_spec
    have heg_anc : Tg.Anc eg₀.id u := hblkgid ▸ Steps.DomTree.valid_root hvg hgesk (List.mem_map_of_mem hblkgm)
      (by show (Tg.reach.find? blkg.id).isSome = true; rw [hblkgid]; exact hgur)
    have hstep_eg : T'.idom.find? (nu R.blks eg₀.id) = some R.b.id := by
      have hRgeg : Rg eg₀.id := ⟨[eg₀.id], .start⟩
      have hreg : inR (nu R.blks eg₀.id) := .inr ⟨eg₀.id, hRgeg, rfl⟩
      rw [mkDomTree_idom hnd']
      simp [hinR_mem' _ hreg, hreg, hidom_copy eg₀.id hRgeg]
    exact (Steps.DomTree.Anc.step hstep_eg .refl).trans (hanc_g_copy heg_anc hu)
  -- SSA check for Case 2
  obtain ⟨hDp, hDB, hDbp, hDpre, -, -, -⟩ := hok.defsOf_full hbd hcnd
  have hssa' : Steps.ssa F' T' = true := by
    refine ssa_intro (hok.defList_nodup hbd hcnd) rfl fun blk hblk hrb' => ?_
    have hrb : inR blk.id := ((mkDomTree_reach hnd' ..).mp hrb').2
    rcases hrb with hxf | ⟨u, hug, hbu⟩
    · obtain ⟨B, hB, hid⟩ := hAf_caller blk.id hxf
      have hxfB : Af B.id := hid ▸ hxf
      have hrtB : (Tf.reach.find? B.id).isSome = true := path_reach hvf hesk hxfB.choose_spec.1
      obtain ⟨hphB, hbdB, htmB⟩ := Steps.ssa_block (hPreWith_ssa hok.hpf) (List.mem_map_of_mem hB) hrtB
      by_cases hBb : B.id = R.b.id
      · -- `R.fix R.b'`!
        have hBe : B = R.b := by
          have h1 := block_of_mem hok.hpf hB
          have h2 := block_of_mem hok.hpf hok.mem
          rw [hBb] at h1; rw [h1] at h2; exact Option.some.inj h2
        subst hBe
        have hblk_eq : blk = (R.fix R.b').skel := by
          have h1 := Steps.block?_of_mem hnd' hblk
          have h2 := Steps.block?_of_mem hnd'
            (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inr (.inl rfl))))
          have hid2 : (R.fix R.b').skel.id = blk.id := hid
          rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
        subst hblk_eq
        refine ⟨fun phi hφ op hop hrop' => ?_, fun k s hs o ho => ?_, fun o ho => by
          simp [H.HBlock.skel, Raw.fix, fixBlock, Raw.b', HTerm.mapOps, Term.mapOps, HTerm.skel, Term.args] at ho⟩
        · have hrop : inR op.2 := ((mkDomTree_reach hnd' ..).mp hrop').2
          have hop_lt : op.2 < nextBlock f := by
            -- `op.2` comes from `R.fix R.b'`'s phis: either caller `< nextBlock f` or `R.c`
            -- and `R.c ∉ inR`!
            rcases hrop with hpf' | ⟨u', hu', hqu⟩
            · exact hAf_lt op.2 hpf'
            · exfalso
              -- Every phi incoming of `R.fix R.b'` is `< nextBlock f` or `= R.c`, never `nu R.blks u'`!
              simp only [H.HBlock.skel, Raw.fix, fixBlock, Raw.b'] at hφ
              obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
              have hgu_ge := nu_lo hok.bfresh (callee_path_copied hok heg₀ hu'.choose_spec).1
              have hgu_in : inDst R.blks (nu R.blks u') = true := by
                obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (callee_path_copied hok heg₀ hu'.choose_spec).1
                simp [nu, hz, inDst_of_runMap hz]
              by_cases hsucc : R.b.term.succs.contains R.b.id = true
              · simp only [hsucc, ↓reduceIte, List.mem_map] at hφ₀
                obtain ⟨φ₁, hφ₁, rfl⟩ := hφ₀
                simp only [mapPhi, retarget, List.mem_map] at hop
                obtain ⟨_, ⟨⟨o₂, q₂⟩, hq₂, hret⟩, rfl⟩ := hop
                simp only [Prod.mk.injEq] at hret
                obtain ⟨rfl, rfl⟩ := hret
                by_cases hqb : q₂ = R.b.id
                · simp only [hqb, beq_self_eq_true, ↓reduceIte] at hqu
                  rw [← hqu, hok.cfresh.2] at hgu_in; cases hgu_in
                · simp only [show (q₂ == R.b.id) = false by simpa using hqb, Bool.false_eq_true, ↓reduceIte] at hqu
                  have := lt_nextBlock (inc_mem_blockLabels hok.mem hφ₁ hq₂); omega
              · simp only [hsucc, Bool.false_eq_true, ↓reduceIte] at hφ₀
                simp only [mapPhi, List.mem_map] at hop
                obtain ⟨⟨o₂, q₂⟩, hq₂, rfl⟩ := hop
                have := lt_nextBlock (inc_mem_blockLabels hok.mem hφ₀ hq₂); omega
          have hrop_af : Af op.2 := by
            rcases hrop with h | ⟨u', hu', hqu⟩
            · exact h
            · have := nu_lo hok.bfresh (callee_path_copied hok heg₀ hu'.choose_spec).1; omega
          have hop_ne_c : op.2 ≠ R.c := by have := hok.cfresh.1; omega
          simp only [H.HBlock.skel, Raw.fix, fixBlock, Raw.b'] at hφ
          obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
          have ⟨φ₁, hφ₁, op₀, hop₀, hop1, hop2, hne_b⟩ : ∃ φ₁ ∈ R.b.phis, ∃ op₀ ∈ φ₁.incoming,
              op.1 = R.sub op₀.1 ∧ op.2 = op₀.2 ∧ op₀.2 ≠ R.b.id := by
            by_cases hsucc : R.b.term.succs.contains R.b.id = true
            · simp only [hsucc, ↓reduceIte, List.mem_map] at hφ₀
              obtain ⟨φ₁, hφ₁, rfl⟩ := hφ₀
              simp only [mapPhi, retarget, List.mem_map] at hop
              obtain ⟨_, ⟨⟨o₂, q₂⟩, hq₂, hret⟩, rfl⟩ := hop
              simp only [Prod.mk.injEq] at hret
              obtain ⟨rfl, rfl⟩ := hret
              by_cases hqb : q₂ = R.b.id
              · simp [hqb] at hop_ne_c
              · simp only [show (q₂ == R.b.id) = false by simpa using hqb, Bool.false_eq_true, ↓reduceIte]
                exact ⟨φ₁, hφ₁, (o₂, q₂), hq₂, rfl, rfl, hqb⟩
            · simp only [hsucc, Bool.false_eq_true, ↓reduceIte] at hφ₀
              simp only [mapPhi, List.mem_map] at hop
              obtain ⟨op₀, hop₀, rfl⟩ := hop
              have hne : op₀.2 ≠ R.b.id := by
                intro he
                obtain ⟨_, _, _, _, hfblk⟩ := cfgOk_spec (hPreWith_cfgOk hok.hpf)
                obtain ⟨bp, hbp, hbpid, hbsucc⟩ :=
                  (((hfblk R.b.skel (List.mem_map_of_mem hok.mem)).2 φ₀ hφ₀).2 op₀.2).mp (List.mem_map_of_mem hop₀)
                rw [skel_blocks, List.mem_map] at hbp
                obtain ⟨Bp, hBp, rfl⟩ := hbp
                have hBpe : Bp = R.b := by
                  have h1 := block_of_mem hok.hpf hBp
                  have h2 := block_of_mem hok.hpf hok.mem
                  have : Bp.id = R.b.id := hbpid.trans he
                  rw [this] at h1; rw [h1] at h2; exact Option.some.inj h2
                subst hBpe
                exact hsucc (List.contains_iff_mem.mpr (by simpa [H.HBlock.skel, skel_succs] using hbsucc))
              exact ⟨φ₀, hφ₀, op₀, hop₀, rfl, rfl, hne⟩
          rw [hop1, hop2]
          have hrop₀ : Af op₀.2 := hop2 ▸ hrop_af
          have hrtP : (Tf.reach.find? op₀.2).isSome = true := path_reach hvf hesk hrop₀.choose_spec.1
          have hpuo := hphB φ₁ hφ₁ op₀ hop₀ hrtP
          cases ho1 : op₀.1 with
          | imm => rfl
          | var v =>
            rw [ho1] at hpuo
            have hdom := Steps.phiUseOkE_sound_of_check hfnd (Steps.DomTree.valid_eulerCheck hvf) hpuo
            have hvnr : v ∉ R.rsIds := by
              intro hvr
              rcases hdom with hp | ⟨d, ha, bk, hbk, hdef⟩
              · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
                exact (call_unique hok.hpf hok.mem hok.body).2.1 p hp' hvr
              · rw [skel_block?] at hbk
                obtain ⟨Bd, hBd, rfl⟩ := Option.map_eq_some_iff.mp hbk
                have hBdm := List.mem_of_find?_eq_some hBd
                have hBdid : Bd.id = d := by simpa using List.find?_some hBd
                by_cases hdb : d = R.b.id
                · exact hAf_not_anc_b hrop₀ hne_b (hdb ▸ ha)
                · rcases hdef with hph | ⟨s, hs, hv⟩
                  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                    exact (call_unique hok.hpf hok.mem hok.body).2.2.1 Bd hBdm φ hφ hvr
                  · simp only [H.HBlock.skel, List.mem_map] at hs
                    obtain ⟨s₀, hs₀, rfl⟩ := hs
                    obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                    exact (call_unique hok.hpf hok.mem hok.body).2.2.2.1 Bd hBdm (hBdid.symm ▸ hdb) s₀ hs₀ dd hdd hvr
            rw [show R.sub (.var v) = .var v from subst_var_other hvnr]
            refine phiUseOkE_of_anc rfl op₀.2 (.var v) ?_
            rcases hdom with hp | ⟨d, ha, hdef⟩
            · exact .inl ((caller_def_in_fraw hok hbd hcnd hvnr).1 hp)
            · rcases (caller_def_in_fraw hok hbd hcnd hvnr).2 d hdef with ⟨_, hphi | ⟨j, hst⟩⟩ | ⟨rfl, -⟩
              · exact .inr (.inl ⟨d, hphi, hvalid.2 (hanc_f_caller ha hrop₀) (hinR_mem' op₀.2 (.inl hrop₀)) (.inl hrop₀)⟩)
              · exact .inr (.inr ⟨d, j, hst, hvalid.2 (hanc_f_caller ha hrop₀) (hinR_mem' op₀.2 (.inl hrop₀)) (.inl hrop₀)⟩)
              · exact absurd ha (hAf_not_anc_b hrop₀ hne_b)
        · -- statement `k` of `R.fix R.b'` (i.e. `R.pre[k]`)
          simp only [H.HBlock.skel, Raw.fix, fixBlock, Raw.b', List.getElem?_map, Option.map_eq_some_iff] at hs ⊢
          obtain ⟨s₁, ⟨s₀, hs₀, rfl⟩, rfl⟩ := hs
          simp only [HStmt.mapOps, HInst.skel_args_mapOps, List.mem_map] at ho
          obtain ⟨o₀, ho₀, rfl⟩ := ho
          have hkl : k < R.pre.length := (List.getElem?_eq_some_iff.mp hs₀).1
          have hgetb : R.b.body[k]? = some s₀ := by
            rw [hok.body, List.getElem?_append_left hkl]; exact hs₀
          have huo := hbdB k ⟨s₀.dsts, s₀.inst.skel⟩ (by simp [List.getElem?_map, hgetb]) o₀ ho₀
          cases ho1 : o₀ with
          | imm => rfl
          | var v =>
            rw [ho1] at huo
            have hdom := Steps.useOkE_sound hfnd hvf huo
            have hvnr : v ∉ R.rsIds := by
              intro hvr
              rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, hj, s', hs', hv⟩⟩ | ⟨d, hne, -, bk, hbk, hdef⟩
              · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
                exact (call_unique hok.hpf hok.mem hok.body).2.1 p hp' hvr
              · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hbk; cases hbk
                obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                exact (call_unique hok.hpf hok.mem hok.body).2.2.1 R.b hok.mem φ hφ hvr
              · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hbk; cases hbk
                simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs'
                obtain ⟨s₂, hs₂, rfl⟩ := hs'
                have hs₂' : s₂ ∈ R.pre := by
                  rw [hok.body, List.getElem?_append_left (by omega)] at hs₂
                  exact List.mem_of_getElem? hs₂
                obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                exact (call_unique hok.hpf hok.mem hok.body).2.2.2.2 s₂ (List.mem_append_left _ hs₂') dd hdd hvr
              · rw [skel_block?] at hbk
                obtain ⟨Bd, hBd, rfl⟩ := Option.map_eq_some_iff.mp hbk
                have hBdm := List.mem_of_find?_eq_some hBd
                have hBdid : Bd.id = d := by simpa using List.find?_some hBd
                rcases hdef with hph | ⟨s', hs', hv⟩
                · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                  exact (call_unique hok.hpf hok.mem hok.body).2.2.1 Bd hBdm φ hφ hvr
                · simp only [H.HBlock.skel, List.mem_map] at hs'
                  obtain ⟨s₂, hs₂, rfl⟩ := hs'
                  obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                  exact (call_unique hok.hpf hok.mem hok.body).2.2.2.1 Bd hBdm (hBdid.symm ▸ hne) s₂ hs₂ dd hdd hvr
            rw [show R.sub (.var v) = .var v from subst_var_other hvnr]
            refine useOkE_of_anc rfl R.b.id k (.var v) ?_
            rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, hj, s', hs', hv⟩⟩ | ⟨d, hne, ha, hdef⟩
            · exact .inl ((caller_def_in_fraw hok hbd hcnd hvnr).1 hp)
            · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hbk; cases hbk
              obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
              exact .inr (.inl ⟨R.b.id, hDbp φ hφ, .inl rfl⟩)
            · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hbk; cases hbk
              simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs'
              obtain ⟨s₂, hs₂, rfl⟩ := hs'
              have hs₂' : R.pre[j]? = some s₂ := by
                rw [hok.body, List.getElem?_append_left (by omega)] at hs₂; exact hs₂
              obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
              exact .inr (.inr ⟨R.b.id, j, hDpre j s₂ hs₂' dd hdd, .inl ⟨rfl, hj⟩⟩)
            · rcases (caller_def_in_fraw hok hbd hcnd hvnr).2 d hdef with ⟨_, hphi | ⟨j, hst⟩⟩ | ⟨rfl, -⟩
              · exact .inr (.inl ⟨d, hphi, .inr ⟨hne, hvalid.2 (hanc_f_caller ha hAf_b) (hinR_mem' R.b.id (.inl hAf_b)) (.inl hAf_b)⟩⟩)
              · exact .inr (.inr ⟨d, j, hst, .inr ⟨hne, hvalid.2 (hanc_f_caller ha hAf_b) (hinR_mem' R.b.id (.inl hAf_b)) (.inl hAf_b)⟩⟩)
              · exact absurd rfl hne
      · -- caller block `B ≠ R.b` in `Af` (exact same logic as Case 1!)
        have hblk_eq : blk = (R.fix B).skel := by
          have h1 := Steps.block?_of_mem hnd' hblk
          have h2 := Steps.block?_of_mem hnd'
            (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inl ⟨B, hB, hBb, rfl⟩)))
          have hid2 : (R.fix B).skel.id = blk.id := hid
          rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
        subst hblk_eq
        have hxfB : Af B.id := hxf
        have hsub_use : ∀ {k : Nat} {o : Operand}, Steps.useOkE (Steps.defsOf f.skel) Tf B.id k o = true →
            Steps.useOkE (Steps.defsOf F') T' B.id k (R.sub o) = true := by
          intro k o huo
          cases o with
          | imm => rfl
          | var v =>
            have hdom := Steps.useOkE_sound hfnd hvf huo
            have hvnr : v ∉ R.rsIds := by
              intro hvr
              rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, -, s, hs, hv⟩⟩ | ⟨d, -, ha, bk, hbk, hdef⟩
              · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
                exact (call_unique hok.hpf hok.mem hok.body).2.1 p hp' hvr
              · rw [skel_block?, block_of_mem hok.hpf hB] at hbk; cases hbk
                obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                exact (call_unique hok.hpf hok.mem hok.body).2.2.1 B hB φ hφ hvr
              · rw [skel_block?, block_of_mem hok.hpf hB] at hbk; cases hbk
                simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs
                obtain ⟨s₀, hs₀, rfl⟩ := hs
                obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                exact (call_unique hok.hpf hok.mem hok.body).2.2.2.1 B hB hBb s₀ (List.mem_of_getElem? hs₀) dd hdd hvr
              · rw [skel_block?] at hbk
                obtain ⟨Bd, hBd, rfl⟩ := Option.map_eq_some_iff.mp hbk
                have hBdm := List.mem_of_find?_eq_some hBd
                have hBdid : Bd.id = d := by simpa using List.find?_some hBd
                by_cases hdb : d = R.b.id
                · exact hAf_not_anc_b hxfB hBb (hdb ▸ ha)
                · rcases hdef with hph | ⟨s, hs, hv⟩
                  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                    exact (call_unique hok.hpf hok.mem hok.body).2.2.1 Bd hBdm φ hφ hvr
                  · simp only [H.HBlock.skel, List.mem_map] at hs
                    obtain ⟨s₀, hs₀, rfl⟩ := hs
                    obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                    exact (call_unique hok.hpf hok.mem hok.body).2.2.2.1 Bd hBdm (hBdid.symm ▸ hdb) s₀ hs₀ dd hdd hvr
            rw [show R.sub (.var v) = .var v from subst_var_other hvnr]
            refine useOkE_of_anc rfl B.id k (.var v) ?_
            rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, hj, s, hs, hv⟩⟩ | ⟨d, hne, ha, hdef⟩
            · exact .inl ((caller_def_in_fraw hok hbd hcnd hvnr).1 hp)
            · rw [skel_block?, block_of_mem hok.hpf hB] at hbk; cases hbk
              obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
              exact .inr (.inl ⟨B.id, (hDB B hB hBb).1 φ hφ, .inl rfl⟩)
            · rw [skel_block?, block_of_mem hok.hpf hB] at hbk; cases hbk
              simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs
              obtain ⟨s₀, hs₀, rfl⟩ := hs
              obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
              exact .inr (.inr ⟨B.id, j, (hDB B hB hBb).2 j s₀ hs₀ dd hdd, .inl ⟨rfl, hj⟩⟩)
            · rcases (caller_def_in_fraw hok hbd hcnd hvnr).2 d hdef with ⟨_, hphi | ⟨j, hst⟩⟩ | ⟨rfl, -⟩
              · exact .inr (.inl ⟨d, hphi, .inr ⟨hne, hvalid.2 (hanc_f_caller ha hxfB) (hinR_mem' B.id (.inl hxfB)) (.inl hxfB)⟩⟩)
              · exact .inr (.inr ⟨d, j, hst, .inr ⟨hne, hvalid.2 (hanc_f_caller ha hxfB) (hinR_mem' B.id (.inl hxfB)) (.inl hxfB)⟩⟩)
              · exact absurd ha (hAf_not_anc_b hxfB hBb)
        refine ⟨fun phi hφ op hop hrop' => ?_, fun k s hs o ho => ?_, fun o ho => ?_⟩
        · have hrop : inR op.2 := ((mkDomTree_reach hnd' ..).mp hrop').2
          have hop_lt : op.2 < nextBlock f := by
            rcases hrop with hpf' | ⟨u', hu', hqu⟩
            · exact hAf_lt op.2 hpf'
            · exfalso
              simp only [H.HBlock.skel, Raw.fix, fixBlock] at hφ
              obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
              have hgu_ge := nu_lo hok.bfresh (callee_path_copied hok heg₀ hu'.choose_spec).1
              have hgu_in : inDst R.blks (nu R.blks u') = true := by
                obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (callee_path_copied hok heg₀ hu'.choose_spec).1
                simp [nu, hz, inDst_of_runMap hz]
              by_cases hsucc : R.b.term.succs.contains B.id = true
              · simp only [hsucc, ↓reduceIte, List.mem_map] at hφ₀
                obtain ⟨φ₁, hφ₁, rfl⟩ := hφ₀
                simp only [mapPhi, retarget, List.mem_map] at hop
                obtain ⟨_, ⟨⟨o₂, q₂⟩, hq₂, hret⟩, rfl⟩ := hop
                simp only [Prod.mk.injEq] at hret
                obtain ⟨rfl, rfl⟩ := hret
                by_cases hqb : q₂ = R.b.id
                · simp only [hqb, beq_self_eq_true, ↓reduceIte] at hqu
                  rw [← hqu, hok.cfresh.2] at hgu_in; cases hgu_in
                · simp only [show (q₂ == R.b.id) = false by simpa using hqb, Bool.false_eq_true, ↓reduceIte] at hqu
                  have := lt_nextBlock (inc_mem_blockLabels hB hφ₁ hq₂); omega
              · simp only [hsucc, Bool.false_eq_true, ↓reduceIte] at hφ₀
                simp only [mapPhi, List.mem_map] at hop
                obtain ⟨⟨o₂, q₂⟩, hq₂, rfl⟩ := hop
                have := lt_nextBlock (inc_mem_blockLabels hB hφ₀ hq₂); omega
          have hrop_af : Af op.2 := by
            rcases hrop with h | ⟨u', hu', hqu⟩
            · exact h
            · have := nu_lo hok.bfresh (callee_path_copied hok heg₀ hu'.choose_spec).1; omega
          have hop_ne_c : op.2 ≠ R.c := by have := hok.cfresh.1; omega
          simp only [H.HBlock.skel, Raw.fix, fixBlock] at hφ
          obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
          have ⟨φ₁, hφ₁, op₀, hop₀, hop1, hop2, hne_b⟩ : ∃ φ₁ ∈ B.phis, ∃ op₀ ∈ φ₁.incoming,
              op.1 = R.sub op₀.1 ∧ op.2 = op₀.2 ∧ op₀.2 ≠ R.b.id := by
            by_cases hsucc : R.b.term.succs.contains B.id = true
            · simp only [hsucc, ↓reduceIte, List.mem_map] at hφ₀
              obtain ⟨φ₁, hφ₁, rfl⟩ := hφ₀
              simp only [mapPhi, retarget, List.mem_map] at hop
              obtain ⟨_, ⟨⟨o₂, q₂⟩, hq₂, hret⟩, rfl⟩ := hop
              simp only [Prod.mk.injEq] at hret
              obtain ⟨rfl, rfl⟩ := hret
              by_cases hqb : q₂ = R.b.id
              · simp [hqb] at hop_ne_c
              · simp only [show (q₂ == R.b.id) = false by simpa using hqb, Bool.false_eq_true, ↓reduceIte]
                exact ⟨φ₁, hφ₁, (o₂, q₂), hq₂, rfl, rfl, hqb⟩
            · simp only [hsucc, Bool.false_eq_true, ↓reduceIte] at hφ₀
              simp only [mapPhi, List.mem_map] at hop
              obtain ⟨op₀, hop₀, rfl⟩ := hop
              have hne : op₀.2 ≠ R.b.id := by
                intro he
                obtain ⟨_, _, _, _, hfblk⟩ := cfgOk_spec (hPreWith_cfgOk hok.hpf)
                obtain ⟨bp, hbp, hbpid, hbsucc⟩ :=
                  (((hfblk B.skel (List.mem_map_of_mem hB)).2 φ₀ hφ₀).2 op₀.2).mp (List.mem_map_of_mem hop₀)
                rw [skel_blocks, List.mem_map] at hbp
                obtain ⟨Bp, hBp, rfl⟩ := hbp
                have hBpe : Bp = R.b := by
                  have h1 := block_of_mem hok.hpf hBp
                  have h2 := block_of_mem hok.hpf hok.mem
                  have : Bp.id = R.b.id := hbpid.trans he
                  rw [this] at h1; rw [h1] at h2; exact Option.some.inj h2
                subst hBpe
                exact hsucc (List.contains_iff_mem.mpr (by simpa [H.HBlock.skel, skel_succs] using hbsucc))
              exact ⟨φ₀, hφ₀, op₀, hop₀, rfl, rfl, hne⟩
          rw [hop1, hop2]
          have hrop₀ : Af op₀.2 := hop2 ▸ hrop_af
          have hrtP : (Tf.reach.find? op₀.2).isSome = true := path_reach hvf hesk hrop₀.choose_spec.1
          have hpuo := hphB φ₁ hφ₁ op₀ hop₀ hrtP
          cases ho1 : op₀.1 with
          | imm => rfl
          | var v =>
            rw [ho1] at hpuo
            have hdom := Steps.phiUseOkE_sound_of_check hfnd (Steps.DomTree.valid_eulerCheck hvf) hpuo
            have hvnr : v ∉ R.rsIds := by
              intro hvr
              rcases hdom with hp | ⟨d, ha, bk, hbk, hdef⟩
              · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
                exact (call_unique hok.hpf hok.mem hok.body).2.1 p hp' hvr
              · rw [skel_block?] at hbk
                obtain ⟨Bd, hBd, rfl⟩ := Option.map_eq_some_iff.mp hbk
                have hBdm := List.mem_of_find?_eq_some hBd
                have hBdid : Bd.id = d := by simpa using List.find?_some hBd
                by_cases hdb : d = R.b.id
                · exact hAf_not_anc_b hrop₀ hne_b (hdb ▸ ha)
                · rcases hdef with hph | ⟨s, hs, hv⟩
                  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                    exact (call_unique hok.hpf hok.mem hok.body).2.2.1 Bd hBdm φ hφ hvr
                  · simp only [H.HBlock.skel, List.mem_map] at hs
                    obtain ⟨s₀, hs₀, rfl⟩ := hs
                    obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                    exact (call_unique hok.hpf hok.mem hok.body).2.2.2.1 Bd hBdm (hBdid.symm ▸ hdb) s₀ hs₀ dd hdd hvr
            rw [show R.sub (.var v) = .var v from subst_var_other hvnr]
            refine phiUseOkE_of_anc rfl op₀.2 (.var v) ?_
            rcases hdom with hp | ⟨d, ha, hdef⟩
            · exact .inl ((caller_def_in_fraw hok hbd hcnd hvnr).1 hp)
            · rcases (caller_def_in_fraw hok hbd hcnd hvnr).2 d hdef with ⟨_, hphi | ⟨j, hst⟩⟩ | ⟨rfl, -⟩
              · exact .inr (.inl ⟨d, hphi, hvalid.2 (hanc_f_caller ha hrop₀) (hinR_mem' op₀.2 (.inl hrop₀)) (.inl hrop₀)⟩)
              · exact .inr (.inr ⟨d, j, hst, hvalid.2 (hanc_f_caller ha hrop₀) (hinR_mem' op₀.2 (.inl hrop₀)) (.inl hrop₀)⟩)
              · exact absurd ha (hAf_not_anc_b hrop₀ hne_b)
        · simp only [H.HBlock.skel, Raw.fix, fixBlock, List.getElem?_map, Option.map_eq_some_iff] at hs
          obtain ⟨s₀, ⟨s₁, hs₁, rfl⟩, rfl⟩ := hs
          simp only [HStmt.mapOps, HInst.skel_args_mapOps, List.mem_map] at ho
          obtain ⟨o₀, ho₀, rfl⟩ := ho
          exact hsub_use (hbdB k ⟨s₁.dsts, s₁.inst.skel⟩ (by simp [List.getElem?_map, hs₁]) o₀ ho₀)
        · simp only [H.HBlock.skel, Raw.fix, fixBlock, HTerm.skel_args_mapOps, List.mem_map] at ho
          obtain ⟨o₀, ho₀, rfl⟩ := ho
          have hlen : (R.fix B).skel.body.length = B.skel.body.length := by simp [H.HBlock.skel, Raw.fix, fixBlock]
          rw [hlen]
          exact hsub_use (htmB o₀ ho₀)
    · -- copied block `nu R.blks u` (`u ∈ Rg`) — 1 call to `copy_block_ssa_all`!
      obtain ⟨hu_m, hgur, -, -, -⟩ := callee_path_copied hok heg₀ hug.choose_spec
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hu_m
      have hnuz : nu R.blks u = z := by simp [nu, hz]
      obtain ⟨cp, hcp, blk', hgb', hcok', rfl⟩ := forall₂_left_mem hok.copies (runPairs_of_runMap hz)
      have hblk_eq : blk = (copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c z blk').skel := by
        have h1 := Steps.block?_of_mem hnd' hblk
        have h2 := Steps.block?_of_mem hnd'
          (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inr (.inr (.inl hcp)))))
        have hid2 : (copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c z blk').skel.id = blk.id := by
          simp [H.HBlock.skel, copyBlock, ← hnuz, ← hbu]
        rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
      subst hblk_eq
      refine copy_block_ssa_all hok hbd hcnd rfl hrb_f (runPairs_of_runMap hz) hgb' hcok' hgur
        (fun u' z' huz' hzr' d ha => ?_) (fun u' z' huz' hzr' => ?_) hrb'
      · have hrm' := runMap_of_mem_runPairs hbd huz'
        have hnu' : nu R.blks u' = z' := by simp [nu, hrm']
        have hr' : inR z' := ((mkDomTree_reach hnd' ..).mp hzr').2
        have hRg' : Rg u' := by
          rcases hr' with hxf' | ⟨u'', hu'', he⟩
          · have := hAf_lt z' hxf'; have := nu_lo hok.bfresh (x := u') (by simp [hrm']); omega
          · have heq := nu_inj hok.bfresh (by simp [hrm']) (callee_path_copied hok heg₀ hu''.choose_spec).1 (hnu'.trans he)
            exact heq ▸ hu''
        rw [← hnu']
        exact hvalid.2 ((hanc_f_caller ha hAf_b).trans (hanc_b_copy hRg'))
          (hinR_mem' _ (.inr ⟨u', hRg', rfl⟩)) (.inr ⟨u', hRg', rfl⟩)
      · have hrm' := runMap_of_mem_runPairs hbd huz'
        have hnu' : nu R.blks u' = z' := by simp [nu, hrm']
        have hr' : inR z' := ((mkDomTree_reach hnd' ..).mp hzr').2
        have hRg' : Rg u' := by
          rcases hr' with hxf' | ⟨u'', hu'', he⟩
          · have := hAf_lt z' hxf'; have := nu_lo hok.bfresh (x := u') (by simp [hrm']); omega
          · have heq := nu_inj hok.bfresh (by simp [hrm']) (callee_path_copied hok heg₀ hu''.choose_spec).1 (hnu'.trans he)
            exact heq ▸ hu''
        refine ⟨(callee_path_copied hok heg₀ hRg'.choose_spec).2.1, fun d ha => ?_⟩
        obtain ⟨bs', hp', -⟩ := path_prefix hRg'.choose_spec (Steps.DomTree.dominates hvg hgesk hRg'.choose_spec ha)
        refine ⟨(callee_path_copied hok heg₀ hp').1, ?_⟩
        rw [← hnu']
        exact hvalid.2 (hanc_g_copy ha hRg') (hinR_mem' _ (.inr ⟨u', hRg', rfl⟩)) (.inr ⟨u', hRg', rfl⟩)
  exact ⟨T', by simp [hPreWith_eq, hcfg', hvalid.1, hssa']⟩

/-- Case 3 of `full_preserves_hPreWith`: `R.b.id` IS reachable from `e₀.id`,
    and AT LEAST ONE returning block of `g` IS reachable from `eg₀.id`. -/
theorem full_pres_case3 {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}
    (hok : R.OkW structs f g Tf Tg) (hbd : runsSrcDisjoint R.blks = true)
    (hrnd : R.returns.Nodup) (hcnd : ∀ φ ∈ R.cphis, inDst R.vals φ.dst = false)
    (hcont : R.cont.isSome = true) {e₀ eg₀ : HBlock} (he₀ : f.blocks.head? = some e₀)
    (heg₀ : g.blocks.head? = some eg₀)
    (hreach_b : ∃ bs, Steps.Path f.skel e₀.id R.b.id bs)
    (hsome_ret : ∃ u ∈ R.returns, ∃ bs, Steps.Path g.skel eg₀.id u bs) :
    ∃ Tf', hPreWith (fraw f R).skel Tf' = true := by
  classical
  set F' := (fraw f R).skel
  have hcfg' : F'.cfgOk = true := full_cfgOk hok hbd hrnd
  have hvf := hPreWith_valid hok.hpf
  have hvg := hPreWith_valid hok.hpg
  have hfnd := hPreWith_ids hok.hpf
  have hgnd := hPreWith_ids hok.hpg
  have hnd' : (F'.blocks.map (·.id)).Nodup := by
    rw [skel_blocks, List.map_map]
    simpa [H.HBlock.skel, Function.comp_def] using hok.blocks_nodup
  have hesk : f.skel.blocks.head? = some e₀.skel := skel_head f he₀
  have hgesk : g.skel.blocks.head? = some eg₀.skel := skel_head g heg₀
  obtain ⟨pe₀, hpe₀, hstf⟩ := valid_step_facts hvf hesk
  obtain ⟨pge₀, hpge₀, hstg⟩ := valid_step_facts hvg hgesk
  have hpe₀' : Tf.post.find? e₀.id = some pe₀ := hpe₀
  have hpge₀' : Tg.post.find? eg₀.id = some pge₀ := hpge₀
  have hrb_f : (Tf.reach.find? R.b.id).isSome = true := path_reach hvf hesk hreach_b.choose_spec
  have hpb_ex : ∃ pb, Tf.post.find? R.b.id = some pb ∧ pb ≤ pe₀ := by
    by_cases hbe : R.b.id = e₀.id
    · exact ⟨pe₀, hbe ▸ hpe₀', Nat.le_refl _⟩
    · obtain ⟨_, kb, kd, -, hkb, -, -, -, hlt, hle⟩ := hstf R.b.skel (List.mem_map_of_mem hok.mem) hrb_f hbe
      exact ⟨kb, hkb, by omega⟩
  obtain ⟨pb, hpb, hpb_le⟩ := hpb_ex
  let M := pge₀ + 3
  -- Reachable sets: `Rf` (caller reachable from `e₀`), `R.c`, and `Rg` (callee reachable from `eg₀`)
  let Rf : Nat → Prop := fun x => ∃ bs, Steps.Path f.skel e₀.id x bs
  let Rg : Nat → Prop := fun u => ∃ bs, Steps.Path g.skel eg₀.id u bs
  have hRf_caller : ∀ x, Rf x → ∃ B ∈ f.blocks, B.id = x := by
    intro x ⟨bs, hp⟩
    cases hp with
    | start => exact ⟨e₀, List.mem_of_mem_head? he₀, rfl⟩
    | edge _ hedge =>
      obtain ⟨blk, hblk, hsucc⟩ := hedge
      obtain ⟨_, _, _, _, hfblk⟩ := cfgOk_spec (hPreWith_cfgOk hok.hpf)
      obtain ⟨bt, hbt, hbtid⟩ := ((hfblk blk (List.mem_of_find?_eq_some hblk)).1 x hsucc).2
      rw [skel_blocks, List.mem_map] at hbt
      obtain ⟨Bt, hBt, rfl⟩ := hbt
      exact ⟨Bt, hBt, hbtid⟩
  have hRf_lt : ∀ x, Rf x → x < nextBlock f := fun x hx => by
    obtain ⟨B, hB, rfl⟩ := hRf_caller x hx; exact hok.lt_of_mem hB
  have hRf_closed : ∀ u v, Rf u → Tf.idom.find? u = some v → Rf v := by
    intro u v ⟨bs, hp⟩ huv
    obtain ⟨bs', hp', -⟩ := path_prefix hp (Steps.DomTree.dominates hvf hesk hp (.step huv .refl))
    exact ⟨bs', hp'⟩
  have hRg_closed : ∀ u v, Rg u → Tg.idom.find? u = some v → Rg v := by
    intro u v ⟨bs, hp⟩ huv
    obtain ⟨bs', hp', -⟩ := path_prefix hp (Steps.DomTree.dominates hvg hgesk hp (.step huv .refl))
    exact ⟨bs', hp'⟩
  have huniq_u : ∀ {u₁ u₂}, Rg u₁ → Rg u₂ → nu R.blks u₁ = nu R.blks u₂ → u₁ = u₂ := fun h1 h2 he =>
    nu_inj hok.bfresh (callee_path_copied hok heg₀ h1.choose_spec).1
      (callee_path_copied hok heg₀ h2.choose_spec).1 he
  have hcopy_ne_c : ∀ u, Rg u → nu R.blks u ≠ R.c := by
    intro u hu he
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (callee_path_copied hok heg₀ hu.choose_spec).1
    have hin : inDst R.blks (nu R.blks u) = true := by simp [nu, hz, inDst_of_runMap hz]
    rw [he, hok.cfresh.2] at hin; cases hin
  -- Unique reachable returning block?
  let uniqRet : Prop := ∃ Rt, Rt ∈ R.returns ∧ Rg Rt ∧ ∀ u ∈ R.returns, Rg u → u = Rt
  let cIdom : Nat := if h : uniqRet then nu R.blks h.choose else R.b.id
  let inR : Nat → Prop := fun x => Rf x ∨ x = R.c ∨ ∃ u, Rg u ∧ x = nu R.blks u
  have hinR_mem' : ∀ x, inR x → ∃ bk ∈ F'.blocks, bk.id = x := by
    intro x hx
    rcases hx with hxf | rfl | ⟨u, hug, rfl⟩
    · obtain ⟨B, hB, rfl⟩ := hRf_caller x hxf
      by_cases hBb : B.id = R.b.id
      · exact ⟨(R.fix R.b').skel, List.mem_map_of_mem (hok.mem_blocks_iff.mpr (.inr (.inl rfl))),
          by simp [H.HBlock.skel, Raw.fix, fixBlock, Raw.b', hBb]⟩
      · exact ⟨(R.fix B).skel, List.mem_map_of_mem (hok.mem_blocks_iff.mpr (.inl ⟨B, hB, hBb, rfl⟩)), rfl⟩
    · exact ⟨R.C.skel, List.mem_map_of_mem (hok.mem_blocks_iff.mpr (.inr (.inr (.inr rfl)))), rfl⟩
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (callee_path_copied hok heg₀ hug.choose_spec).1
      obtain ⟨cp, hcp, blk, -, -, rfl⟩ := forall₂_left_mem hok.copies (runPairs_of_runMap hz)
      exact ⟨_, List.mem_map_of_mem (hok.mem_blocks_iff.mpr (.inr (.inr (.inl hcp)))),
        by simp [H.HBlock.skel, copyBlock, nu, hz]⟩
  let idomFn : Nat → Option Nat := fun x =>
    if x < nextBlock f then
      match Tf.idom.find? x with
      | some d => if d = R.b.id then some R.c else some d
      | none => none
    else if x = R.c then some cIdom
    else if h : ∃ u, Rg u ∧ x = nu R.blks u then
      let u := h.choose
      if u = eg₀.id then some R.b.id else (Tg.idom.find? u).map (nu R.blks)
    else none
  let postFn : Nat → Nat := fun x =>
    if x < nextBlock f then (Tf.post.find? x).getD 0 * M + M
    else if x = R.c then pb * M + 1
    else if h : ∃ u, Rg u ∧ x = nu R.blks u then
      pb * M + 2 + (Tg.post.find? h.choose).getD 0
    else 0
  have hidom_caller : ∀ x, Rf x → idomFn x =
      match Tf.idom.find? x with
      | some d => if d = R.b.id then some R.c else some d
      | none => none := fun x hx => by
    dsimp only [idomFn]; rw [if_pos (hRf_lt x hx)]
  have hpost_caller : ∀ x, Rf x → postFn x = (Tf.post.find? x).getD 0 * M + M := fun x hx => by
    dsimp only [postFn]; rw [if_pos (hRf_lt x hx)]
  have hidom_c : idomFn R.c = some cIdom := by
    have hnotlt : ¬ R.c < nextBlock f := by have := hok.cfresh.1; omega
    dsimp only [idomFn]; rw [if_neg hnotlt, if_pos rfl]
  have hpost_c : postFn R.c = pb * M + 1 := by
    have hnotlt : ¬ R.c < nextBlock f := by have := hok.cfresh.1; omega
    dsimp only [postFn]; rw [if_neg hnotlt, if_pos rfl]
  have hidom_copy : ∀ u, Rg u → idomFn (nu R.blks u) =
      if u = eg₀.id then some R.b.id else (Tg.idom.find? u).map (nu R.blks) := by
    intro u hu
    have hge := nu_lo hok.bfresh (callee_path_copied hok heg₀ hu.choose_spec).1
    have hnotlt : ¬ nu R.blks u < nextBlock f := by omega
    have hnec : nu R.blks u ≠ R.c := hcopy_ne_c u hu
    have hex : ∃ u', Rg u' ∧ nu R.blks u = nu R.blks u' := ⟨u, hu, rfl⟩
    dsimp only [idomFn]
    rw [if_neg hnotlt, if_neg hnec, dif_pos hex]
    have heq : hex.choose = u := huniq_u hex.choose_spec.1 hu hex.choose_spec.2.symm
    rw [heq]
  have hpost_copy : ∀ u, Rg u → postFn (nu R.blks u) = pb * M + 2 + (Tg.post.find? u).getD 0 := by
    intro u hu
    have hge := nu_lo hok.bfresh (callee_path_copied hok heg₀ hu.choose_spec).1
    have hnotlt : ¬ nu R.blks u < nextBlock f := by omega
    have hnec : nu R.blks u ≠ R.c := hcopy_ne_c u hu
    have hex : ∃ u', Rg u' ∧ nu R.blks u = nu R.blks u' := ⟨u, hu, rfl⟩
    dsimp only [postFn]
    rw [if_neg hnotlt, if_neg hnec, dif_pos hex]
    have heq : hex.choose = u := huniq_u hex.choose_spec.1 hu hex.choose_spec.2.symm
    rw [heq]
  let e' := if e₀.id == R.b.id then R.fix R.b' else R.fix e₀
  have hesk' : F'.blocks.head? = some e'.skel := by
    show ((fraw f R).blocks.map H.HBlock.skel).head? = _
    rw [List.head?_map]
    show (R.blocks f).head?.map H.HBlock.skel = _
    rw [R.head_blocks f, he₀]; rfl
  have he'id : e'.skel.id = e₀.id := by
    dsimp [e', H.HBlock.skel]
    by_cases h : e₀.id = R.b.id
    · simp [h, Raw.fix, fixBlock, Raw.b']
    · simp [h, Raw.fix, fixBlock]
  have hRf_e₀ : Rf e₀.id := ⟨[e₀.id], .start⟩
  have hRf_b : Rf R.b.id := hreach_b
  have hpost_e' : postFn e'.skel.id = pe₀ * M + M := by
    rw [he'id, hpost_caller e₀.id hRf_e₀, hpe₀']; rfl
  -- Helper: `T'` defined up front so we can prove ancestry lemmas before/inside `mkDomTree_valid`!
  set T' := mkDomTree F' inR idomFn postFn (postFn e'.skel.id)
  have hanc_g_copy : ∀ {d u}, Tg.Anc d u → Rg u → T'.Anc (nu R.blks d) (nu R.blks u) := fun {d u} ha hu =>
    anc_lift_map hRg_closed (fun u' v' hu' huv' => by
      have hid_eg : Tg.idom.find? eg₀.id = none := (Steps.DomTree.valid_entry_core hvg hgesk).2
      have hu'_ne : u' ≠ eg₀.id := by intro he; subst he; rw [hid_eg] at huv'; cases huv'
      have hru' : inR (nu R.blks u') := .inr (.inr ⟨u', hu', rfl⟩)
      rw [mkDomTree_idom hnd']
      simp [hinR_mem' _ hru', hru', hidom_copy u' hu', hu'_ne, huv']) ha hu
  have hanc_b_copy : ∀ {u}, Rg u → T'.Anc R.b.id (nu R.blks u) := fun {u} hu => by
    obtain ⟨_, hgur, blkg, hblkgm, hblkgid⟩ := callee_path_copied hok heg₀ hu.choose_spec
    have heg_anc : Tg.Anc eg₀.id u := hblkgid ▸ Steps.DomTree.valid_root hvg hgesk (List.mem_map_of_mem hblkgm)
      (by show (Tg.reach.find? blkg.id).isSome = true; rw [hblkgid]; exact hgur)
    have hstep_eg : T'.idom.find? (nu R.blks eg₀.id) = some R.b.id := by
      have hRgeg : Rg eg₀.id := ⟨[eg₀.id], .start⟩
      have hreg : inR (nu R.blks eg₀.id) := .inr (.inr ⟨eg₀.id, hRgeg, rfl⟩)
      rw [mkDomTree_idom hnd']
      simp [hinR_mem' _ hreg, hreg, hidom_copy eg₀.id hRgeg]
    exact (Steps.DomTree.Anc.step hstep_eg .refl).trans (hanc_g_copy heg_anc hu)
  have hanc_b_c : T'.Anc R.b.id R.c := by
    have hstep_c : T'.idom.find? R.c = some cIdom := by
      have hrc : inR R.c := .inr (.inl rfl)
      rw [mkDomTree_idom hnd']
      simp [hinR_mem' _ hrc, hrc, hidom_c]
    by_cases hu : uniqRet
    · have hc_eq : cIdom = nu R.blks hu.choose := by simp [cIdom, hu]
      rw [hc_eq] at hstep_c
      exact (hanc_b_copy hu.choose_spec.2.1).trans (Steps.DomTree.Anc.step hstep_c .refl)
    · have hc_eq : cIdom = R.b.id := by simp [cIdom, hu]
      rw [hc_eq] at hstep_c
      exact Steps.DomTree.Anc.step hstep_c .refl
  have ⟨hanc_c_strict, hanc_f_caller⟩ :
      (∀ {x : Nat}, Tf.Anc R.b.id x → Rf x → x ≠ R.b.id → T'.Anc R.c x) ∧
      (∀ {d x : Nat}, Tf.Anc d x → Rf x → T'.Anc d x) :=
    anc_lift_split hRf_closed
      (fun u v hu huv hne => by
        have hru : inR u := .inl hu
        rw [mkDomTree_idom hnd']
        simp [hinR_mem' u hru, hru, hidom_caller u hu, huv, hne])
      (fun u hu huv => by
        have hru : inR u := .inl hu
        rw [mkDomTree_idom hnd']
        simp [hinR_mem' u hru, hru, hidom_caller u hu, huv])
      hanc_b_c
  -- Validate `T'`
  have hvalid := mkDomTree_valid hesk' hnd' inR idomFn postFn
    (.inl (he'id.symm ▸ hRf_e₀))
    (by
      rw [he'id, hidom_caller e₀.id hRf_e₀]
      have hnone : Tf.idom.find? e₀.id = none := (Steps.DomTree.valid_entry_core hvf hesk).2
      simp [hnone])
    (fun blk hblk hrb hne => by
      rw [he'id] at hne
      rcases hrb with hxf | hbc | ⟨u, hug, hbu⟩
      · obtain ⟨B, hB, hid⟩ := hRf_caller blk.id hxf
        have hrt : (Tf.reach.find? B.skel.id).isSome = true := by
          show (Tf.reach.find? B.id).isSome = true
          rw [hid]; exact path_reach hvf hesk hxf.choose_spec
        obtain ⟨d, kb, kd, hidd, hkb, hkd, -, -, hlt, hle⟩ :=
          hstf B.skel (List.mem_map_of_mem hB) hrt (by show B.id ≠ e₀.id; rw [hid]; exact hne)
        have hidd' : Tf.idom.find? blk.id = some d := by rw [← hid]; exact hidd
        have hkb' : Tf.post.find? blk.id = some kb := by rw [← hid]; exact hkb
        have hdr := hRf_closed blk.id d hxf hidd'
        by_cases hdb : d = R.b.id
        · subst hdb
          rw [hpb] at hkd; cases hkd
          refine ⟨R.c, by rw [hidom_caller blk.id hxf, hidd']; simp, hinR_mem' R.c (.inr (.inl rfl)), .inr (.inl rfl), ?_, ?_⟩
          · rw [hpost_caller blk.id hxf, hpost_c, hkb']
            simp only [Option.getD_some]
            have : (kb + 1) * M ≤ pb * M := Nat.mul_le_mul_right M hlt
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
          · rw [hpost_c, hpost_e']
            have : pb * M ≤ pe₀ * M := Nat.mul_le_mul_right M hpb_le
            have : 1 < M := by omega
            omega
        · refine ⟨d, by rw [hidom_caller blk.id hxf, hidd']; simp [hdb], hinR_mem' d (.inl hdr), .inl hdr, ?_, ?_⟩
          · rw [hpost_caller blk.id hxf, hpost_caller d hdr, hkb', hkd]
            simp only [Option.getD_some]; exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlt (by omega)) M
          · rw [hpost_caller d hdr, hpost_e', hkd]
            simp only [Option.getD_some]; exact Nat.add_le_add_right (Nat.mul_le_mul_right M hle) M
      · rw [hbc]
        by_cases hu : uniqRet
        · set Rt := hu.choose
          have hRt_g : Rg Rt := hu.choose_spec.2.1
          have hc_eq : cIdom = nu R.blks Rt := by simp [cIdom, hu, Rt]
          have hRt_post_le : (Tg.post.find? Rt).getD 0 ≤ pge₀ := by
            obtain ⟨_, hrtg, blkR, hblkRm, hblkRid⟩ := callee_path_copied hok heg₀ hRt_g.choose_spec
            by_cases hre : Rt = eg₀.id
            · rw [hre, hpge₀']; exact Nat.le_refl _
            · obtain ⟨_, kb, kd, -, hkb, -, -, -, hlt, hle⟩ :=
                hstg blkR.skel (List.mem_map_of_mem hblkRm)
                  (by show (Tg.reach.find? blkR.id).isSome = true; rw [hblkRid]; exact hrtg)
                  (by show blkR.id ≠ eg₀.id; rw [hblkRid]; exact hre)
              have hkb' : Tg.post.find? Rt = some kb := by rw [← hblkRid]; exact hkb
              rw [hkb']; simp only [Option.getD_some]; omega
          refine ⟨nu R.blks Rt, by rw [hidom_c, hc_eq], hinR_mem' _ (.inr (.inr ⟨Rt, hRt_g, rfl⟩)),
            .inr (.inr ⟨Rt, hRt_g, rfl⟩), ?_, ?_⟩
          · rw [hpost_c, hpost_copy Rt hRt_g]; omega
          · rw [hpost_copy Rt hRt_g, hpost_e']
            have : pb * M ≤ pe₀ * M := Nat.mul_le_mul_right M hpb_le
            dsimp only [M] at this ⊢; omega
        · have hc_eq : cIdom = R.b.id := by simp [cIdom, hu]
          refine ⟨R.b.id, by rw [hidom_c, hc_eq], hinR_mem' R.b.id (.inl hRf_b), .inl hRf_b, ?_, ?_⟩
          · rw [hpost_c, hpost_caller R.b.id hRf_b, hpb]; simp only [Option.getD_some, M]; omega
          · rw [hpost_caller R.b.id hRf_b, hpost_e', hpb]
            simp only [Option.getD_some]; exact Nat.add_le_add_right (Nat.mul_le_mul_right M hpb_le) M
      · rw [hbu]
        by_cases hue : u = eg₀.id
        · subst hue
          refine ⟨R.b.id, by rw [hidom_copy eg₀.id hug]; simp, hinR_mem' R.b.id (.inl hRf_b), .inl hRf_b, ?_, ?_⟩
          · rw [hpost_copy eg₀.id hug, hpost_caller R.b.id hRf_b, hpge₀', hpb]
            simp only [Option.getD_some, M]; omega
          · rw [hpost_caller R.b.id hRf_b, hpost_e', hpb]
            simp only [Option.getD_some]; exact Nat.add_le_add_right (Nat.mul_le_mul_right M hpb_le) M
        · obtain ⟨_, hgur, blkg, hblkgm, hblkgid⟩ := callee_path_copied hok heg₀ hug.choose_spec
          obtain ⟨d, kb, kd, hidd, hkb, hkd, -, -, hlt, hle⟩ :=
            hstg blkg.skel (List.mem_map_of_mem hblkgm)
              (by show (Tg.reach.find? blkg.id).isSome = true; rw [hblkgid]; exact hgur)
              (by show blkg.id ≠ eg₀.id; rw [hblkgid]; exact hue)
          have hidd' : Tg.idom.find? u = some d := by rw [← hblkgid]; exact hidd
          have hkb' : Tg.post.find? u = some kb := by rw [← hblkgid]; exact hkb
          have hdr := hRg_closed u d hug hidd'
          refine ⟨nu R.blks d, by rw [hidom_copy u hug, if_neg hue, hidd']; rfl,
            hinR_mem' _ (.inr (.inr ⟨d, hdr, rfl⟩)), .inr (.inr ⟨d, hdr, rfl⟩), ?_, ?_⟩
          · rw [hpost_copy u hug, hpost_copy d hdr, hkb', hkd]; simp only [Option.getD_some]; omega
          · rw [hpost_copy d hdr, hpost_e', hkd]; simp only [Option.getD_some, M]
            have : pb * (pge₀ + 3) ≤ pe₀ * (pge₀ + 3) := Nat.mul_le_mul_right _ hpb_le
            omega)
    (fun blk hblk hrb b hb => by
      rcases hrb with hxf | hbc | ⟨u, hug, hbu⟩
      · obtain ⟨B, hB, hid⟩ := hRf_caller blk.id hxf
        by_cases hBb : B.id = R.b.id
        · have hblk_eq : blk = (R.fix R.b').skel := by
            have h1 := Steps.block?_of_mem hnd' hblk
            have h2 := Steps.block?_of_mem hnd'
              (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inr (.inl rfl))))
            have hid2 : (R.fix R.b').skel.id = blk.id := by simp [H.HBlock.skel, Raw.fix, fixBlock, Raw.b', ← hBb, hid]
            rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
          subst hblk_eq
          simp only [H.HBlock.skel, Raw.fix, fixBlock, Raw.b', HTerm.mapOps, Term.mapOps,
            HTerm.skel, Term.succs, List.mem_singleton] at hb
          subst hb
          obtain ⟨eg', heg', hE⟩ := hok.entry
          rw [heg₀] at heg'; cases heg'
          have hnuE : R.E = nu R.blks eg₀.id := by simp [nu, hE]
          have hRgeg : Rg eg₀.id := ⟨[eg₀.id], .start⟩
          refine ⟨hinR_mem' _ (.inr (.inr ⟨eg₀.id, hRgeg, hnuE⟩)), .inr (.inr ⟨eg₀.id, hRgeg, hnuE⟩),
            .inr ⟨R.b.id, ?_, .inr .refl⟩⟩
          rw [hnuE, hidom_copy eg₀.id hRgeg]; simp
        · have hblk_eq : blk = (R.fix B).skel := by
            have h1 := Steps.block?_of_mem hnd' hblk
            have h2 := Steps.block?_of_mem hnd'
              (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inl ⟨B, hB, hBb, rfl⟩)))
            have hid2 : (R.fix B).skel.id = blk.id := hid
            rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
          subst hblk_eq
          have hb' : b ∈ B.skel.term.succs := by
            simpa [H.HBlock.skel, Raw.fix, fixBlock, skel_succs, mapOps_succs] using hb
          have hxfB : Rf B.id := hxf
          have hedge : Steps.Edge f.skel B.id b := ⟨B.skel, Steps.block?_of_mem hfnd (List.mem_map_of_mem hB), hb'⟩
          have hrb' : Rf b := ⟨b :: hxfB.choose, .edge hxfB.choose_spec hedge⟩
          refine ⟨hinR_mem' b (.inl hrb'), .inl hrb', ?_⟩
          by_cases hbe : b = e'.skel.id
          · exact .inl hbe
          · right
            have hrt := path_reach hvf hesk hxfB.choose_spec
            have hbe' : b ≠ e₀.id := by rw [← he'id]; exact hbe
            obtain ⟨d, hidd, hanc⟩ := Steps.DomTree.valid_edge_ne hvf hesk hrt hedge hbe'
            by_cases hdb : d = R.b.id
            · subst hdb
              exact ⟨R.c, by rw [hidom_caller b hrb', hidd]; simp, .inr (hanc_c_strict hanc hxfB hBb)⟩
            · exact ⟨d, by rw [hidom_caller b hrb', hidd]; simp [hdb], .inr (hanc_f_caller hanc hxfB)⟩
      · -- edges out of `R.C` (same successors as `R.b`!)
        have hblk_eq : blk = R.C.skel := by
          have h1 := Steps.block?_of_mem hnd' hblk
          have h2 := Steps.block?_of_mem hnd'
            (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inr (.inr (.inr rfl)))))
          have hid2 : R.C.skel.id = blk.id := hbc.symm
          rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
        subst hblk_eq
        have hb' : b ∈ R.b.skel.term.succs := by
          simpa [H.HBlock.skel, Raw.C, skel_succs, mapOps_succs] using hb
        have hedge : Steps.Edge f.skel R.b.id b := ⟨R.b.skel, Steps.block?_of_mem hfnd (List.mem_map_of_mem hok.mem), hb'⟩
        have hrb' : Rf b := ⟨b :: hRf_b.choose, .edge hRf_b.choose_spec hedge⟩
        refine ⟨hinR_mem' b (.inl hrb'), .inl hrb', ?_⟩
        by_cases hbe : b = e'.skel.id
        · exact .inl hbe
        · right
          have hbe' : b ≠ e₀.id := by rw [← he'id]; exact hbe
          obtain ⟨d, hidd, hanc⟩ := Steps.DomTree.valid_edge_ne hvf hesk hrb_f hedge hbe'
          by_cases hdb : d = R.b.id
          · subst hdb
            exact ⟨R.c, by rw [hidom_caller b hrb', hidd]; simp, .inr .refl⟩
          · exact ⟨d, by rw [hidom_caller b hrb', hidd]; simp [hdb], .inr ((hanc_f_caller hanc hRf_b).trans hanc_b_c)⟩
      · -- edges out of copied block `nu R.blks u` (`u ∈ Rg`)
        obtain ⟨hu_m, hgur, blkg, hblkgm, hblkgid⟩ := callee_path_copied hok heg₀ hug.choose_spec
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hu_m
        have hnuz : nu R.blks u = z := by simp [nu, hz]
        obtain ⟨cp, hcp, blk', hgb', hcok', rfl⟩ := forall₂_left_mem hok.copies (runPairs_of_runMap hz)
        have hblk_eq : blk = (copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c z blk').skel := by
          have h1 := Steps.block?_of_mem hnd' hblk
          have h2 := Steps.block?_of_mem hnd'
            (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inr (.inr (.inl hcp)))))
          have hid2 : (copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c z blk').skel.id = blk.id := by
            simp [H.HBlock.skel, copyBlock, ← hnuz, ← hbu]
          rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
        subst hblk_eq
        simp only [H.HBlock.skel, copyBlock, skel_succs, copyTerm_succs] at hb
        have hblkid' : blk'.id = u := by simpa using List.find?_some hgb'
        cases hterm : blk'.term with
        | base t =>
          cases t with
          | ret os =>
            simp only [hterm, List.mem_singleton] at hb
            subst hb
            have hu_ret : u ∈ R.returns := hblkid' ▸ ((copyOk_spec hcok').2.2.2.2 os hterm).2
            refine ⟨hinR_mem' R.c (.inr (.inl rfl)), .inr (.inl rfl), .inr ⟨cIdom, hidom_c, .inr ?_⟩⟩
            by_cases huq : uniqRet
            · have heq : u = huq.choose := huq.choose_spec.2.2 u hu_ret hug
              have hc_eq : cIdom = nu R.blks huq.choose := by simp [cIdom, huq]
              rw [hc_eq, ← heq, hnuz]; exact .refl
            · have hc_eq : cIdom = R.b.id := by simp [cIdom, huq]
              rw [hc_eq, ← hnuz]; exact hanc_b_copy hug
          | _ =>
            rw [hterm] at hb
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
            have hv' : v ∈ blk'.skel.term.succs := by rw [H.HBlock.skel, skel_succs, hterm]; exact hv
            have hedge : Steps.Edge g.skel u v := ⟨blk'.skel, by rw [skel_block?, hgb']; rfl, hv'⟩
            have hrv : Rg v := ⟨v :: hug.choose, .edge hug.choose_spec hedge⟩
            refine ⟨hinR_mem' _ (.inr (.inr ⟨v, hrv, rfl⟩)), .inr (.inr ⟨v, hrv, rfl⟩), ?_⟩
            obtain ⟨eg₁, heg₁, _, _, hgblk⟩ := cfgOk_spec (hPreWith_cfgOk hok.hpg)
            rw [hgesk] at heg₁; cases heg₁
            have hv_ne_eg : v ≠ eg₀.id :=
              ((hgblk blk'.skel (List.mem_map_of_mem (List.mem_of_find?_eq_some hgb'))).1 v hv').1
            obtain ⟨dg, hidg, hancg⟩ := Steps.DomTree.valid_edge_ne hvg hgesk hgur hedge hv_ne_eg
            right
            refine ⟨nu R.blks dg, by rw [hidom_copy v hrv, if_neg hv_ne_eg, hidg]; rfl, .inr ?_⟩
            rw [← hnuz]; exact hanc_g_copy hancg hug
        | _ =>
          rw [hterm] at hb
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
          have hv' : v ∈ blk'.skel.term.succs := by rw [H.HBlock.skel, skel_succs, hterm]; exact hv
          have hedge : Steps.Edge g.skel u v := ⟨blk'.skel, by rw [skel_block?, hgb']; rfl, hv'⟩
          have hrv : Rg v := ⟨v :: hug.choose, .edge hug.choose_spec hedge⟩
          refine ⟨hinR_mem' _ (.inr (.inr ⟨v, hrv, rfl⟩)), .inr (.inr ⟨v, hrv, rfl⟩), ?_⟩
          obtain ⟨eg₁, heg₁, _, _, hgblk⟩ := cfgOk_spec (hPreWith_cfgOk hok.hpg)
          rw [hgesk] at heg₁; cases heg₁
          have hv_ne_eg : v ≠ eg₀.id :=
            ((hgblk blk'.skel (List.mem_map_of_mem (List.mem_of_find?_eq_some hgb'))).1 v hv').1
          obtain ⟨dg, hidg, hancg⟩ := Steps.DomTree.valid_edge_ne hvg hgesk hgur hedge hv_ne_eg
          right
          refine ⟨nu R.blks dg, by rw [hidom_copy v hrv, if_neg hv_ne_eg, hidg]; rfl, .inr ?_⟩
          rw [← hnuz]; exact hanc_g_copy hancg hug)
  -- Helper: `T'.anc` for any `T'.Anc` ending in `inR`
  have hanc_T' : ∀ {d x}, T'.Anc d x → inR x → T'.anc d x = true := fun ha hx =>
    hvalid.2 ha (hinR_mem' _ hx) hx
  -- Helper: call result `r ∈ R.rsIds` mapped by `R.sub (.var r)` dominates `R.c` (at `useOkE` and `phiUseOkE`)
  -- and strictly dominates any `X` with `T'.Anc R.c X` and `X ≠ R.c`!
  obtain ⟨hDp, hDB, hDbp, hDpre, hDcp, hDpost, -⟩ := hok.defsOf_full hbd hcnd
  have hres_dom_c : ∀ r ∈ R.rsIds,
      (∀ k, Steps.useOkE (Steps.defsOf F') T' R.c k (R.sub (.var r)) = true) ∧
      Steps.phiUseOkE (Steps.defsOf F') T' R.c (R.sub (.var r)) = true ∧
      (∀ X, inR X → T'.Anc R.c X → X ≠ R.c →
        (∀ k, Steps.useOkE (Steps.defsOf F') T' X k (R.sub (.var r)) = true) ∧
        Steps.phiUseOkE (Steps.defsOf F') T' X (R.sub (.var r)) = true) := by
    intro r hr
    rcases hok.cont with ⟨hcn, -⟩ | ⟨-, hco⟩
    · rw [hcn] at hcont; cases hcont
    obtain ⟨hnd_rs, -⟩ := call_unique hok.hpf hok.mem hok.body
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    rcases hco.shape with ⟨Rt, blkR, os, hrt, -, hgR, htermR, hf2, hres⟩ |
        ⟨ps, rets, hres, hpsnd, -, hrets, hcp⟩
    · -- Single return: `R.returns = [Rt]`, so `uniqRet` holds with `Rt`!
      have hRt_g : Rg Rt := by
        obtain ⟨u, hu, hgu⟩ := hsome_ret
        rw [hrt, List.mem_singleton] at hu; exact hu ▸ hgu
      have huniq : uniqRet := ⟨Rt, by rw [hrt]; simp, hRt_g, fun u hu _ => by rw [hrt, List.mem_singleton] at hu; exact hu⟩
      have hchoose : huniq.choose = Rt := huniq.choose_spec.2.2 Rt (by rw [hrt]; simp) hRt_g |> Eq.symm
      have hc_idom_Rt : T'.idom.find? R.c = some (nu R.blks Rt) := by
        have hrc : inR R.c := .inr (.inl rfl)
        rw [mkDomTree_idom hnd']
        simp [hinR_mem' R.c hrc, hrc, hidom_c, cIdom, huniq, hchoose]
      have hsub_eq : R.sub (.var (R.rs[i]).1) = sigma g.params R.args R.vals (os[i]'(by
          have := hco.len; rw [hres, List.length_map] at this; omega)) := by
        unfold Raw.sub
        rw [subst_var_res hnd_rs hco.len.symm hi]
        simp only [hres, List.getElem_map]
      rw [hsub_eq]
      set o := os[i]'(by have := hco.len; rw [hres, List.length_map] at this; omega)
      obtain ⟨hRtm, hRtr, -, -, -⟩ := callee_path_copied hok heg₀ hRt_g.choose_spec
      obtain ⟨zR, hzR⟩ := Option.isSome_iff_exists.mp hRtm
      have hnuR : nu R.blks Rt = zR := by simp [nu, hzR]
      have hRtm_g : blkR ∈ g.blocks := List.mem_of_find?_eq_some hgR
      have hRtid : blkR.id = Rt := by simpa using List.find?_some hgR
      obtain ⟨-, -, htmR⟩ := Steps.ssa_block (hPreWith_ssa hok.hpg) (List.mem_map_of_mem hRtm_g)
        (by show (Tg.reach.find? blkR.id).isSome = true; rw [hRtid]; exact hRtr)
      have huo : Steps.useOkE (Steps.defsOf g.skel) Tg Rt blkR.skel.body.length o = true := by
        have := htmR o (by simp [H.HBlock.skel, htermR, HTerm.skel, Term.args, o, List.getElem_mem])
        simpa [H.HBlock.skel, hRtid] using this
      have hpuo_zR : Steps.phiUseOkE (Steps.defsOf F') T' zR (sigma g.params R.args R.vals o) = true :=
        copy_op_phiUseOkE hok hbd hcnd rfl hrb_f (runPairs_of_runMap hzR)
          (fun d ha => hanc_T' ((hanc_f_caller ha hRf_b).trans (hnuR ▸ hanc_b_copy hRt_g))
            (.inr (.inr ⟨Rt, hRt_g, hnuR.symm⟩)))
          (fun d ha => by
            obtain ⟨bs', hp', -⟩ := path_prefix hRt_g.choose_spec (Steps.DomTree.dominates hvg hgesk hRt_g.choose_spec ha)
            exact ⟨(callee_path_copied hok heg₀ hp').1,
              hanc_T' (hnuR ▸ hanc_g_copy ha hRt_g) (.inr (.inr ⟨Rt, hRt_g, hnuR.symm⟩))⟩)
          (phiUseOkE_of_useOkE_end huo)
      -- Now lift `phiUseOkE` at `zR = nu R.blks Rt` across `T'.idom R.c = some zR` to `R.c` and any `X` below `R.c`!
      have hstep_c : T'.Anc zR R.c := Steps.DomTree.Anc.step (hnuR ▸ hc_idom_Rt) .refl
      cases hsig : sigma g.params R.args R.vals o with
      | imm => exact ⟨fun _ => rfl, rfl, fun _ _ _ _ => ⟨fun _ => rfl, rfl⟩⟩
      | var v =>
        rw [hsig] at hpuo_zR
        simp only [Steps.phiUseOkE, Steps.DomTree.ancE, T', mkDomTree, List.isEmpty_nil, ↓reduceIte] at hpuo_zR
        cases hDv : (Steps.defsOf F').find? v with
        | none => simp [hDv] at hpuo_zR
        | some defv =>
          simp only [hDv] at hpuo_zR
          cases defv with
          | param =>
            exact ⟨fun k => useOkE_of_anc rfl R.c k (.var v) (.inl hDv),
              phiUseOkE_of_anc rfl R.c (.var v) (.inl hDv),
              fun X _ _ _ => ⟨fun k => useOkE_of_anc rfl X k (.var v) (.inl hDv),
                phiUseOkE_of_anc rfl X (.var v) (.inl hDv)⟩⟩
          | phi d =>
            have ha_dz : T'.Anc d zR := Steps.DomTree.anc_sound hpuo_zR
            have ha_dc : T'.Anc d R.c := ha_dz.trans hstep_c
            have hpost_mono : ∀ {a b}, T'.Anc a b → inR b → postFn b ≤ postFn a := by
              intro a b ha
              induction ha with
              | refl => intro _; exact Nat.le_refl _
              | @step b₁ p₁ hp' _ ih =>
                intro hb
                obtain ⟨pe', hpe', hst'⟩ := valid_step_facts hvalid.1 hesk'
                obtain ⟨bk, hbk, hbkid⟩ := hinR_mem' _ hb
                have hrbk : (T'.reach.find? bk.id).isSome = true := (mkDomTree_reach hnd' ..).mpr ⟨⟨bk, hbk, rfl⟩, hbkid.symm ▸ hb⟩
                have hne_e : bk.id ≠ e'.skel.id := by
                  intro he; rw [hbkid] at he; rw [he] at hp'
                  have hnone : T'.idom.find? e'.skel.id = none := (Steps.DomTree.valid_entry_core hvalid.1 hesk').2
                  rw [hnone] at hp'; cases hp'
                obtain ⟨d', kb', kd', hid', hkb', hkd', hdr', -, hlt', -⟩ := hst' bk hbk hrbk hne_e
                rw [hbkid] at hid' hkb'
                change T'.idom.find? b₁ = some d' at hid'
                rw [hp'] at hid'; cases hid'
                have hp₁r : inR p₁ := ((mkDomTree_reach hnd' ..).mp hdr').2
                rw [mkDomTree_post hnd'] at hkb' hkd'
                simp only [hinR_mem' b₁ hb, hb, and_self, ↓reduceIte, Option.some.injEq] at hkb'
                simp only [hinR_mem' p₁ hp₁r, hp₁r, and_self, ↓reduceIte, Option.some.injEq] at hkd'
                have := ih hp₁r
                omega
            have hlt_cz : postFn R.c < postFn zR := by
              rw [hpost_c, ← hnuR, hpost_copy Rt hRt_g]; omega
            have hle_zd : postFn zR ≤ postFn d := hpost_mono ha_dz (.inr (.inr ⟨Rt, hRt_g, hnuR.symm⟩))
            have hd_ne_c : d ≠ R.c := fun he => by rw [he] at hle_zd; omega
            refine ⟨fun k => useOkE_of_anc rfl R.c k (.var v) (.inr (.inl ⟨d, hDv, .inr ⟨hd_ne_c, hanc_T' ha_dc (.inr (.inl rfl))⟩⟩)),
              phiUseOkE_of_anc rfl R.c (.var v) (.inr (.inl ⟨d, hDv, hanc_T' ha_dc (.inr (.inl rfl))⟩)),
              fun X hXr haX _ => ?_⟩
            have hle_Xc : postFn X ≤ postFn R.c := hpost_mono haX hXr
            have hd_ne_X : d ≠ X := fun he => by rw [he] at hle_zd; omega
            exact ⟨fun k => useOkE_of_anc rfl X k (.var v) (.inr (.inl ⟨d, hDv, .inr ⟨hd_ne_X, hanc_T' (ha_dc.trans haX) hXr⟩⟩)),
              phiUseOkE_of_anc rfl X (.var v) (.inr (.inl ⟨d, hDv, hanc_T' (ha_dc.trans haX) hXr⟩))⟩
          | stmt d j =>
            have ha_dz : T'.Anc d zR := Steps.DomTree.anc_sound hpuo_zR
            have ha_dc : T'.Anc d R.c := ha_dz.trans hstep_c
            have hpost_mono : ∀ {a b}, T'.Anc a b → inR b → postFn b ≤ postFn a := by
              intro a b ha
              induction ha with
              | refl => intro _; exact Nat.le_refl _
              | @step b₁ p₁ hp' _ ih =>
                intro hb
                obtain ⟨pe', hpe', hst'⟩ := valid_step_facts hvalid.1 hesk'
                obtain ⟨bk, hbk, hbkid⟩ := hinR_mem' _ hb
                have hrbk : (T'.reach.find? bk.id).isSome = true := (mkDomTree_reach hnd' ..).mpr ⟨⟨bk, hbk, rfl⟩, hbkid.symm ▸ hb⟩
                have hne_e : bk.id ≠ e'.skel.id := by
                  intro he; rw [hbkid] at he; rw [he] at hp'
                  have hnone : T'.idom.find? e'.skel.id = none := (Steps.DomTree.valid_entry_core hvalid.1 hesk').2
                  rw [hnone] at hp'; cases hp'
                obtain ⟨d', kb', kd', hid', hkb', hkd', hdr', -, hlt', -⟩ := hst' bk hbk hrbk hne_e
                rw [hbkid] at hid' hkb'
                change T'.idom.find? b₁ = some d' at hid'
                rw [hp'] at hid'; cases hid'
                have hp₁r : inR p₁ := ((mkDomTree_reach hnd' ..).mp hdr').2
                rw [mkDomTree_post hnd'] at hkb' hkd'
                simp only [hinR_mem' b₁ hb, hb, and_self, ↓reduceIte, Option.some.injEq] at hkb'
                simp only [hinR_mem' p₁ hp₁r, hp₁r, and_self, ↓reduceIte, Option.some.injEq] at hkd'
                have := ih hp₁r
                omega
            have hlt_cz : postFn R.c < postFn zR := by
              rw [hpost_c, ← hnuR, hpost_copy Rt hRt_g]; omega
            have hle_zd : postFn zR ≤ postFn d := hpost_mono ha_dz (.inr (.inr ⟨Rt, hRt_g, hnuR.symm⟩))
            have hd_ne_c : d ≠ R.c := fun he => by rw [he] at hle_zd; omega
            refine ⟨fun k => useOkE_of_anc rfl R.c k (.var v) (.inr (.inr ⟨d, j, hDv, .inr ⟨hd_ne_c, hanc_T' ha_dc (.inr (.inl rfl))⟩⟩)),
              phiUseOkE_of_anc rfl R.c (.var v) (.inr (.inr ⟨d, j, hDv, hanc_T' ha_dc (.inr (.inl rfl))⟩)),
              fun X hXr haX _ => ?_⟩
            have hle_Xc : postFn X ≤ postFn R.c := hpost_mono haX hXr
            have hd_ne_X : d ≠ X := fun he => by rw [he] at hle_zd; omega
            exact ⟨fun k => useOkE_of_anc rfl X k (.var v) (.inr (.inr ⟨d, j, hDv, .inr ⟨hd_ne_X, hanc_T' (ha_dc.trans haX) hXr⟩⟩)),
              phiUseOkE_of_anc rfl X (.var v) (.inr (.inr ⟨d, j, hDv, hanc_T' (ha_dc.trans haX) hXr⟩))⟩
    · -- Multi-return: `R.sub (.var r) = .var ps[i]`, defined by a phi of `R.c`!
      have hpl : ps.length = R.rs.length := by rw [← hco.len, hres, List.length_map]
      have hsub_eq : R.sub (.var (R.rs[i]).1) = .var (ps[i]'(by omega)) := by
        unfold Raw.sub
        rw [subst_var_res hnd_rs hco.len.symm hi]
        simp only [hres, List.getElem_map]
      rw [hsub_eq]
      let φ : Phi := ⟨ps[i]'(by omega), (R.rs[i]).2, rets.map fun (q : Nat × List Operand) =>
        (sigma g.params R.args R.vals (q.2.getD i (.imm 0 0)), nu R.blks q.1)⟩
      have hmem : φ ∈ R.cphis := by
        rw [hcp, List.mem_reverse, List.mem_map]
        refine ⟨((R.rs[i], ps[i]'(by omega)), i), ?_, rfl⟩
        have hil : i < (R.rs.zip ps).length := by simp; omega
        have : ((R.rs.zip ps).zipIdx)[i]'(by simpa using hil) = ((R.rs.zip ps)[i], i) := by
          simp [List.getElem_zipIdx]
        rw [show ((R.rs[i], ps[i]'(by omega)), i) = ((R.rs.zip ps)[i], i) by simp [List.getElem_zip], ← this]
        exact List.getElem_mem _
      have hDv : (Steps.defsOf F').find? (ps[i]'(by omega)) = some (.phi R.c) := hDcp φ hmem
      refine ⟨fun k => useOkE_of_anc rfl R.c k (.var _) (.inr (.inl ⟨R.c, hDv, .inl rfl⟩)),
        phiUseOkE_of_anc rfl R.c (.var _) (.inr (.inl ⟨R.c, hDv, hanc_T' .refl (.inr (.inl rfl))⟩)),
        fun X hXr haX hXne =>
          ⟨fun k => useOkE_of_anc rfl X k (.var _) (.inr (.inl ⟨R.c, hDv, .inr ⟨hXne.symm, hanc_T' haX hXr⟩⟩)),
           phiUseOkE_of_anc rfl X (.var _) (.inr (.inl ⟨R.c, hDv, hanc_T' haX hXr⟩))⟩⟩
  -- Now prove `Steps.ssa F' T' = true`!
  have hssa' : Steps.ssa F' T' = true := by
    refine ssa_intro (hok.defList_nodup hbd hcnd) rfl fun blk hblk hrb' => ?_
    have hrb : inR blk.id := ((mkDomTree_reach hnd' ..).mp hrb').2
    rcases hrb with hxf | hbc | ⟨u, hug, hbu⟩
    · -- Caller block (`R.fix R.b'` or `R.fix B` with `B ≠ R.b`)
      obtain ⟨B, hB, hid⟩ := hRf_caller blk.id hxf
      have hxfB : Rf B.id := hid ▸ hxf
      have hrtB : (Tf.reach.find? B.id).isSome = true := path_reach hvf hesk hxfB.choose_spec
      obtain ⟨hphB, hbdB, htmB⟩ := Steps.ssa_block (hPreWith_ssa hok.hpf) (List.mem_map_of_mem hB) hrtB
      -- Shared phi helper for ANY caller block `B` (works for BOTH `B = R.b` and `B ≠ R.b`!)
      have hcaller_phi : ∀ (B' : HBlock), B'.phis = (R.fix B).phis →
          ∀ phi ∈ B'.skel.phis, ∀ op ∈ phi.incoming, (T'.reach.find? op.2).isSome = true →
            Steps.phiUseOkE (Steps.defsOf F') T' op.2 op.1 = true := by
        intro B' hB'phis phi hφ op hop hrop'
        have hrop : inR op.2 := ((mkDomTree_reach hnd' ..).mp hrop').2
        simp only [H.HBlock.skel, hB'phis, Raw.fix, fixBlock] at hφ
        obtain ⟨φ₀, hφ₀, rfl⟩ := List.mem_map.mp hφ
        -- Unpack `op`: either `(R.sub o₀, R.c)` (retargeted from `(o₀, R.b.id)`) or `(R.sub o₀, q₀)` (`q₀ ≠ R.b.id`)
        have ⟨φ₁, hφ₁, o₀, q₀, hq₀, hop1, hq_case⟩ : ∃ φ₁ ∈ B.phis, ∃ o₀ q₀, (o₀, q₀) ∈ φ₁.incoming ∧
            op.1 = R.sub o₀ ∧ ((q₀ = R.b.id ∧ op.2 = R.c) ∨ (q₀ ≠ R.b.id ∧ op.2 = q₀)) := by
          by_cases hsucc : R.b.term.succs.contains B.id = true
          · simp only [hsucc, ↓reduceIte, List.mem_map] at hφ₀
            obtain ⟨φ₁, hφ₁, rfl⟩ := hφ₀
            simp only [mapPhi, retarget, List.mem_map] at hop
            obtain ⟨⟨o₁, q₁⟩, ⟨⟨o₂, q₂⟩, hq₂, hret⟩, rfl⟩ := hop
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hret
            by_cases hqb : q₂ = R.b.id
            · exact ⟨φ₁, hφ₁, o₂, q₂, hq₂, rfl, .inl ⟨hqb, by simp [hqb]⟩⟩
            · exact ⟨φ₁, hφ₁, o₂, q₂, hq₂, rfl, .inr ⟨hqb, by simp [hqb]⟩⟩
          · simp only [hsucc, Bool.false_eq_true, ↓reduceIte] at hφ₀
            simp only [mapPhi, List.mem_map] at hop
            obtain ⟨⟨o₂, q₂⟩, hq₂, rfl⟩ := hop
            have hqb : q₂ ≠ R.b.id := by
              intro he
              obtain ⟨_, _, _, _, hfblk⟩ := cfgOk_spec (hPreWith_cfgOk hok.hpf)
              obtain ⟨bp, hbp, hbpid, hbsucc⟩ :=
                (((hfblk B.skel (List.mem_map_of_mem hB)).2 φ₀ hφ₀).2 q₂).mp (List.mem_map_of_mem hq₂)
              rw [skel_blocks, List.mem_map] at hbp
              obtain ⟨Bp, hBp, rfl⟩ := hbp
              have hBpe : Bp = R.b := by
                have h1 := block_of_mem hok.hpf hBp
                have h2 := block_of_mem hok.hpf hok.mem
                have : Bp.id = R.b.id := hbpid.trans he
                rw [this] at h1; rw [h1] at h2; exact Option.some.inj h2
              subst hBpe
              exact hsucc (List.contains_iff_mem.mpr (by simpa [H.HBlock.skel, skel_succs] using hbsucc))
            exact ⟨φ₀, hφ₀, o₂, q₂, hq₂, rfl, .inr ⟨hqb, rfl⟩⟩
        rw [hop1]
        rcases hq_case with ⟨rfl, hpc⟩ | ⟨hne_b, hpq⟩
        · -- Incoming from `R.c` (retargeted from `R.b.id`)!
          rw [hpc]
          have hpuo := hphB φ₁ hφ₁ (o₀, R.b.id) hq₀ hrb_f
          cases ho1 : o₀ with
          | imm => rfl
          | var v =>
            rw [ho1] at hpuo
            by_cases hvr : v ∈ R.rsIds
            · exact (hres_dom_c v hvr).2.1
            · rw [show R.sub (.var v) = .var v from subst_var_other hvr]
              have hdom := Steps.phiUseOkE_sound_of_check hfnd (Steps.DomTree.valid_eulerCheck hvf) hpuo
              refine phiUseOkE_of_anc rfl R.c (.var v) ?_
              rcases hdom with hp | ⟨d, ha, hdef⟩
              · exact .inl ((caller_def_in_fraw hok hbd hcnd hvr).1 hp)
              · rcases (caller_def_in_fraw hok hbd hcnd hvr).2 d hdef with ⟨_, hphi | ⟨j, hst⟩⟩ | ⟨rfl, hphi | ⟨j, -, hst⟩ | ⟨j, hst⟩⟩
                · exact .inr (.inl ⟨d, hphi, hanc_T' ((hanc_f_caller ha hRf_b).trans hanc_b_c) (.inr (.inl rfl))⟩)
                · exact .inr (.inr ⟨d, j, hst, hanc_T' ((hanc_f_caller ha hRf_b).trans hanc_b_c) (.inr (.inl rfl))⟩)
                · exact .inr (.inl ⟨R.b.id, hphi, hanc_T' hanc_b_c (.inr (.inl rfl))⟩)
                · exact .inr (.inr ⟨R.b.id, j, hst, hanc_T' hanc_b_c (.inr (.inl rfl))⟩)
                · exact .inr (.inr ⟨R.c, j, hst, hanc_T' .refl (.inr (.inl rfl))⟩)
        · -- Incoming from `q₀ ≠ R.b.id` (caller block in `Rf`!)
          rw [hpq]
          have hqlt : q₀ < nextBlock f := lt_nextBlock (inc_mem_blockLabels hB hφ₁ hq₀)
          have hqRf : Rf q₀ := by
            rw [hpq] at hrop
            rcases hrop with h | he | ⟨u', hu', he⟩
            · exact h
            · have := hok.cfresh.1; omega
            · have := nu_lo hok.bfresh (callee_path_copied hok heg₀ hu'.choose_spec).1; omega
          have hrtQ : (Tf.reach.find? q₀).isSome = true := path_reach hvf hesk hqRf.choose_spec
          have hpuo := hphB φ₁ hφ₁ (o₀, q₀) hq₀ hrtQ
          cases ho1 : o₀ with
          | imm => rfl
          | var v =>
            rw [ho1] at hpuo
            have hdom := Steps.phiUseOkE_sound_of_check hfnd (Steps.DomTree.valid_eulerCheck hvf) hpuo
            by_cases hvr : v ∈ R.rsIds
            · -- `v ∈ R.rsIds` is defined in `R.b.id`, so `Tf.Anc R.b.id q₀` and `q₀ ≠ R.b.id`, hence `T'.Anc R.c q₀`!
              have ha_bq : Tf.Anc R.b.id q₀ := by
                rcases hdom with hp | ⟨d, ha, bk, hbk, hdef⟩
                · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
                  exact absurd hvr ((call_unique hok.hpf hok.mem hok.body).2.1 p hp')
                · rw [skel_block?] at hbk
                  obtain ⟨Bd, hBd, rfl⟩ := Option.map_eq_some_iff.mp hbk
                  have hBdm := List.mem_of_find?_eq_some hBd
                  have hBdid : Bd.id = d := by simpa using List.find?_some hBd
                  by_cases hdb : d = R.b.id
                  · exact hdb ▸ ha
                  · exfalso
                    rcases hdef with hph | ⟨s, hs, hv⟩
                    · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                      exact (call_unique hok.hpf hok.mem hok.body).2.2.1 Bd hBdm φ hφ hvr
                    · simp only [H.HBlock.skel, List.mem_map] at hs
                      obtain ⟨s₀, hs₀, rfl⟩ := hs
                      obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                      exact (call_unique hok.hpf hok.mem hok.body).2.2.2.1 Bd hBdm (hBdid.symm ▸ hdb) s₀ hs₀ dd hdd hvr
              have hq_ne_c : q₀ ≠ R.c := by have := hok.cfresh.1; omega
              exact ((hres_dom_c v hvr).2.2 q₀ (.inl hqRf) (hanc_c_strict ha_bq hqRf hne_b) hq_ne_c).2
            · rw [show R.sub (.var v) = .var v from subst_var_other hvr]
              refine phiUseOkE_of_anc rfl q₀ (.var v) ?_
              rcases hdom with hp | ⟨d, ha, hdef⟩
              · exact .inl ((caller_def_in_fraw hok hbd hcnd hvr).1 hp)
              · rcases (caller_def_in_fraw hok hbd hcnd hvr).2 d hdef with ⟨_, hphi | ⟨j, hst⟩⟩ | ⟨rfl, hphi | ⟨j, -, hst⟩ | ⟨j, hst⟩⟩
                · exact .inr (.inl ⟨d, hphi, hanc_T' (hanc_f_caller ha hqRf) (.inl hqRf)⟩)
                · exact .inr (.inr ⟨d, j, hst, hanc_T' (hanc_f_caller ha hqRf) (.inl hqRf)⟩)
                · exact .inr (.inl ⟨R.b.id, hphi, hanc_T' (hanc_f_caller ha hqRf) (.inl hqRf)⟩)
                · exact .inr (.inr ⟨R.b.id, j, hst, hanc_T' (hanc_f_caller ha hqRf) (.inl hqRf)⟩)
                · exact .inr (.inr ⟨R.c, j, hst, hanc_T' (hanc_c_strict ha hqRf hne_b) (.inl hqRf)⟩)
      by_cases hBb : B.id = R.b.id
      · -- `R.fix R.b'`
        have hBe : B = R.b := by
          have h1 := block_of_mem hok.hpf hB
          have h2 := block_of_mem hok.hpf hok.mem
          rw [hBb] at h1; rw [h1] at h2; exact Option.some.inj h2
        subst hBe
        have hblk_eq : blk = (R.fix R.b').skel := by
          have h1 := Steps.block?_of_mem hnd' hblk
          have h2 := Steps.block?_of_mem hnd'
            (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inr (.inl rfl))))
          have hid2 : (R.fix R.b').skel.id = blk.id := hid
          rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
        subst hblk_eq
        refine ⟨hcaller_phi (R.fix R.b') rfl, fun k s hs o ho => ?_, fun o ho => by
          simp [H.HBlock.skel, Raw.fix, fixBlock, Raw.b', HTerm.mapOps, Term.mapOps, HTerm.skel, Term.args] at ho⟩
        simp only [H.HBlock.skel, Raw.fix, fixBlock, Raw.b', List.getElem?_map, Option.map_eq_some_iff] at hs ⊢
        obtain ⟨s₁, ⟨s₀, hs₀, rfl⟩, rfl⟩ := hs
        simp only [HStmt.mapOps, HInst.skel_args_mapOps, List.mem_map] at ho
        obtain ⟨o₀, ho₀, rfl⟩ := ho
        have hkl : k < R.pre.length := (List.getElem?_eq_some_iff.mp hs₀).1
        have hgetb : R.b.body[k]? = some s₀ := by
          rw [hok.body, List.getElem?_append_left hkl]; exact hs₀
        have huo := hbdB k ⟨s₀.dsts, s₀.inst.skel⟩ (by simp [List.getElem?_map, hgetb]) o₀ ho₀
        cases ho1 : o₀ with
        | imm => rfl
        | var v =>
          rw [ho1] at huo
          have hdom := Steps.useOkE_sound hfnd hvf huo
          have hvnr : v ∉ R.rsIds := by
            intro hvr
            rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, hj, s', hs', hv⟩⟩ | ⟨d, hne, -, bk, hbk, hdef⟩
            · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
              exact (call_unique hok.hpf hok.mem hok.body).2.1 p hp' hvr
            · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hbk; cases hbk
              obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
              exact (call_unique hok.hpf hok.mem hok.body).2.2.1 R.b hok.mem φ hφ hvr
            · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hbk; cases hbk
              simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs'
              obtain ⟨s₂, hs₂, rfl⟩ := hs'
              have hs₂' : s₂ ∈ R.pre := by
                rw [hok.body, List.getElem?_append_left (by omega)] at hs₂
                exact List.mem_of_getElem? hs₂
              obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
              exact (call_unique hok.hpf hok.mem hok.body).2.2.2.2 s₂ (List.mem_append_left _ hs₂') dd hdd hvr
            · rw [skel_block?] at hbk
              obtain ⟨Bd, hBd, rfl⟩ := Option.map_eq_some_iff.mp hbk
              have hBdm := List.mem_of_find?_eq_some hBd
              have hBdid : Bd.id = d := by simpa using List.find?_some hBd
              rcases hdef with hph | ⟨s', hs', hv⟩
              · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                exact (call_unique hok.hpf hok.mem hok.body).2.2.1 Bd hBdm φ hφ hvr
              · simp only [H.HBlock.skel, List.mem_map] at hs'
                obtain ⟨s₂, hs₂, rfl⟩ := hs'
                obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                exact (call_unique hok.hpf hok.mem hok.body).2.2.2.1 Bd hBdm (hBdid.symm ▸ hne) s₂ hs₂ dd hdd hvr
          rw [show R.sub (.var v) = .var v from subst_var_other hvnr]
          refine useOkE_of_anc rfl R.b.id k (.var v) ?_
          rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, hj, s', hs', hv⟩⟩ | ⟨d, hne, ha, hdef⟩
          · exact .inl ((caller_def_in_fraw hok hbd hcnd hvnr).1 hp)
          · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hbk; cases hbk
            obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
            exact .inr (.inl ⟨R.b.id, hDbp φ hφ, .inl rfl⟩)
          · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hbk; cases hbk
            simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs'
            obtain ⟨s₂, hs₂, rfl⟩ := hs'
            have hs₂' : R.pre[j]? = some s₂ := by
              rw [hok.body, List.getElem?_append_left (by omega)] at hs₂; exact hs₂
            obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
            exact .inr (.inr ⟨R.b.id, j, hDpre j s₂ hs₂' dd hdd, .inl ⟨rfl, hj⟩⟩)
          · rcases (caller_def_in_fraw hok hbd hcnd hvnr).2 d hdef with ⟨_, hphi | ⟨j, hst⟩⟩ | ⟨rfl, -⟩
            · exact .inr (.inl ⟨d, hphi, .inr ⟨hne, hanc_T' (hanc_f_caller ha hRf_b) (.inl hRf_b)⟩⟩)
            · exact .inr (.inr ⟨d, j, hst, .inr ⟨hne, hanc_T' (hanc_f_caller ha hRf_b) (.inl hRf_b)⟩⟩)
            · exact absurd rfl hne
      · -- `R.fix B` with `B ≠ R.b`
        have hblk_eq : blk = (R.fix B).skel := by
          have h1 := Steps.block?_of_mem hnd' hblk
          have h2 := Steps.block?_of_mem hnd'
            (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inl ⟨B, hB, hBb, rfl⟩)))
          have hid2 : (R.fix B).skel.id = blk.id := hid
          rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
        subst hblk_eq
        have hB_ne_c : B.id ≠ R.c := by have := hok.lt_of_mem hB; have := hok.cfresh.1; omega
        have hsub_use : ∀ {k : Nat} {o : Operand}, Steps.useOkE (Steps.defsOf f.skel) Tf B.id k o = true →
            Steps.useOkE (Steps.defsOf F') T' B.id k (R.sub o) = true := by
          intro k o huo
          cases o with
          | imm => rfl
          | var v =>
            have hdom := Steps.useOkE_sound hfnd hvf huo
            by_cases hvr : v ∈ R.rsIds
            · -- `v ∈ R.rsIds` is defined in `R.b.id`, so `Tf.Anc R.b.id B.id` and `B.id ≠ R.b.id`, hence `T'.Anc R.c B.id`!
              have ha_bB : Tf.Anc R.b.id B.id := by
                rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, -, s, hs, hv⟩⟩ | ⟨d, -, ha, bk, hbk, hdef⟩
                · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
                  exact absurd hvr ((call_unique hok.hpf hok.mem hok.body).2.1 p hp')
                · rw [skel_block?, block_of_mem hok.hpf hB] at hbk; cases hbk
                  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                  exact absurd hvr ((call_unique hok.hpf hok.mem hok.body).2.2.1 B hB φ hφ)
                · rw [skel_block?, block_of_mem hok.hpf hB] at hbk; cases hbk
                  simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs
                  obtain ⟨s₀, hs₀, rfl⟩ := hs
                  obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                  exact absurd hvr ((call_unique hok.hpf hok.mem hok.body).2.2.2.1 B hB hBb s₀ (List.mem_of_getElem? hs₀) dd hdd)
                · rw [skel_block?] at hbk
                  obtain ⟨Bd, hBd, rfl⟩ := Option.map_eq_some_iff.mp hbk
                  have hBdm := List.mem_of_find?_eq_some hBd
                  have hBdid : Bd.id = d := by simpa using List.find?_some hBd
                  by_cases hdb : d = R.b.id
                  · exact hdb ▸ ha
                  · exfalso
                    rcases hdef with hph | ⟨s, hs, hv⟩
                    · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                      exact (call_unique hok.hpf hok.mem hok.body).2.2.1 Bd hBdm φ hφ hvr
                    · simp only [H.HBlock.skel, List.mem_map] at hs
                      obtain ⟨s₀, hs₀, rfl⟩ := hs
                      obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                      exact (call_unique hok.hpf hok.mem hok.body).2.2.2.1 Bd hBdm (hBdid.symm ▸ hdb) s₀ hs₀ dd hdd hvr
              exact ((hres_dom_c v hvr).2.2 B.id (.inl hxfB) (hanc_c_strict ha_bB hxfB hBb) hB_ne_c).1 k
            · rw [show R.sub (.var v) = .var v from subst_var_other hvr]
              refine useOkE_of_anc rfl B.id k (.var v) ?_
              rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, hj, s, hs, hv⟩⟩ | ⟨d, hne, ha, hdef⟩
              · exact .inl ((caller_def_in_fraw hok hbd hcnd hvr).1 hp)
              · rw [skel_block?, block_of_mem hok.hpf hB] at hbk; cases hbk
                obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                exact .inr (.inl ⟨B.id, (hDB B hB hBb).1 φ hφ, .inl rfl⟩)
              · rw [skel_block?, block_of_mem hok.hpf hB] at hbk; cases hbk
                simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs
                obtain ⟨s₀, hs₀, rfl⟩ := hs
                obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                exact .inr (.inr ⟨B.id, j, (hDB B hB hBb).2 j s₀ hs₀ dd hdd, .inl ⟨rfl, hj⟩⟩)
              · rcases (caller_def_in_fraw hok hbd hcnd hvr).2 d hdef with ⟨_, hphi | ⟨j, hst⟩⟩ | ⟨rfl, hphi | ⟨j, -, hst⟩ | ⟨j, hst⟩⟩
                · exact .inr (.inl ⟨d, hphi, .inr ⟨hne, hanc_T' (hanc_f_caller ha hxfB) (.inl hxfB)⟩⟩)
                · exact .inr (.inr ⟨d, j, hst, .inr ⟨hne, hanc_T' (hanc_f_caller ha hxfB) (.inl hxfB)⟩⟩)
                · exact .inr (.inl ⟨R.b.id, hphi, .inr ⟨hne, hanc_T' (hanc_f_caller ha hxfB) (.inl hxfB)⟩⟩)
                · exact .inr (.inr ⟨R.b.id, j, hst, .inr ⟨hne, hanc_T' (hanc_f_caller ha hxfB) (.inl hxfB)⟩⟩)
                · exact .inr (.inr ⟨R.c, j, hst, .inr ⟨hB_ne_c.symm, hanc_T' (hanc_c_strict ha hxfB hBb) (.inl hxfB)⟩⟩)
        refine ⟨hcaller_phi (R.fix B) rfl, fun k s hs o ho => ?_, fun o ho => ?_⟩
        · simp only [H.HBlock.skel, Raw.fix, fixBlock, List.getElem?_map, Option.map_eq_some_iff] at hs
          obtain ⟨s₀, ⟨s₁, hs₁, rfl⟩, rfl⟩ := hs
          simp only [HStmt.mapOps, HInst.skel_args_mapOps, List.mem_map] at ho
          obtain ⟨o₀, ho₀, rfl⟩ := ho
          exact hsub_use (hbdB k ⟨s₁.dsts, s₁.inst.skel⟩ (by simp [List.getElem?_map, hs₁]) o₀ ho₀)
        · simp only [H.HBlock.skel, Raw.fix, fixBlock, HTerm.skel_args_mapOps, List.mem_map] at ho
          obtain ⟨o₀, ho₀, rfl⟩ := ho
          have hlen : (R.fix B).skel.body.length = B.skel.body.length := by simp [H.HBlock.skel, Raw.fix, fixBlock]
          rw [hlen]
          exact hsub_use (htmB o₀ ho₀)
    · -- Continuation `R.C`!
      have hblk_eq : blk = R.C.skel := by
        have h1 := Steps.block?_of_mem hnd' hblk
        have h2 := Steps.block?_of_mem hnd'
          (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inr (.inr (.inr rfl)))))
        have hid2 : R.C.skel.id = blk.id := hbc.symm
        rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
      subst hblk_eq
      obtain ⟨-, hbdb, htmb⟩ := Steps.ssa_block (hPreWith_ssa hok.hpf) (List.mem_map_of_mem hok.mem) hrb_f
      have hsub_C : ∀ {k : Nat} {o : Operand},
          Steps.useOkE (Steps.defsOf f.skel) Tf R.b.id (R.pre.length + 1 + k) o = true →
          Steps.useOkE (Steps.defsOf F') T' R.c k (R.sub o) = true := by
        intro k o huo
        cases o with
        | imm => rfl
        | var v =>
          by_cases hvr : v ∈ R.rsIds
          · exact (hres_dom_c v hvr).1 k
          · rw [show R.sub (.var v) = .var v from subst_var_other hvr]
            have hdom := Steps.useOkE_sound hfnd hvf huo
            have hb_ne_c : R.b.id ≠ R.c := by have := hok.lt_of_mem hok.mem; have := hok.cfresh.1; omega
            refine useOkE_of_anc rfl R.c k (.var v) ?_
            rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, hj, s', hs', hv⟩⟩ | ⟨d, hne, ha, hdef⟩
            · exact .inl ((caller_def_in_fraw hok hbd hcnd hvr).1 hp)
            · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hbk; cases hbk
              obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
              exact .inr (.inl ⟨R.b.id, hDbp φ hφ, .inr ⟨hb_ne_c, hanc_T' hanc_b_c (.inr (.inl rfl))⟩⟩)
            · rw [skel_block?, block_of_mem hok.hpf hok.mem] at hbk; cases hbk
              simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs'
              obtain ⟨s₂, hs₂, rfl⟩ := hs'
              obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
              by_cases hjp : j < R.pre.length
              · have hs₂' : R.pre[j]? = some s₂ := by
                  rw [hok.body, List.getElem?_append_left hjp] at hs₂; exact hs₂
                exact .inr (.inr ⟨R.b.id, j, hDpre j s₂ hs₂' dd hdd, .inr ⟨hb_ne_c, hanc_T' hanc_b_c (.inr (.inl rfl))⟩⟩)
              · by_cases hje : j = R.pre.length
                · subst hje
                  rw [hok.body, List.getElem?_append_right (Nat.le_refl _)] at hs₂
                  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hs₂
                  subst hs₂
                  exact absurd (List.mem_map_of_mem hdd) hvr
                · have hs₂' : R.post[j - R.pre.length - 1]? = some s₂ := by
                    rw [hok.body, List.getElem?_append_right (by omega)] at hs₂
                    have hsub1 : j - R.pre.length = (j - R.pre.length - 1) + 1 := by omega
                    rw [hsub1, List.getElem?_cons_succ] at hs₂
                    exact hs₂
                  exact .inr (.inr ⟨R.c, j - R.pre.length - 1, hDpost _ s₂ hs₂' dd hdd, .inl ⟨rfl, by omega⟩⟩)
            · have hd_lt : d < nextBlock f := by
                obtain ⟨bd, hbd', -⟩ := hdef
                rw [skel_block?] at hbd'
                obtain ⟨Bd, hBd, -⟩ := Option.map_eq_some_iff.mp hbd'
                have hid' : Bd.id = d := by simpa using List.find?_some hBd
                exact hid' ▸ hok.lt_of_mem (List.mem_of_find?_eq_some hBd)
              have hd_ne_c : d ≠ R.c := by have := hok.cfresh.1; omega
              rcases (caller_def_in_fraw hok hbd hcnd hvr).2 d hdef with ⟨_, hphi | ⟨j, hst⟩⟩ | ⟨rfl, -⟩
              · exact .inr (.inl ⟨d, hphi, .inr ⟨hd_ne_c, hanc_T' ((hanc_f_caller ha hRf_b).trans hanc_b_c) (.inr (.inl rfl))⟩⟩)
              · exact .inr (.inr ⟨d, j, hst, .inr ⟨hd_ne_c, hanc_T' ((hanc_f_caller ha hRf_b).trans hanc_b_c) (.inr (.inl rfl))⟩⟩)
              · exact absurd rfl hne
      refine ⟨fun phi hφ op hop hrop' => ?_, fun k s hs o ho => ?_, fun o ho => ?_⟩
      · -- `R.C`'s phis (`R.cphis`)!
        rcases hok.cont with ⟨hcn, -⟩ | ⟨-, hco⟩
        · rw [hcn] at hcont; cases hcont
        rcases hco.shape with ⟨_, _, _, _, hcp, -, -, -, -⟩ | ⟨ps, rets, -, -, -, hrets, hcp⟩
        · simp [H.HBlock.skel, Raw.C, hcp] at hφ
        simp only [H.HBlock.skel, Raw.C, hcp, List.mem_reverse, List.mem_map] at hφ
        obtain ⟨⟨⟨d, pv⟩, i⟩, hmem_i, rfl⟩ := hφ
        have hi_lt : i < R.rs.length := by
          have := List.mem_zipIdx_iff_getElem?.mp hmem_i
          have h1 := (List.getElem?_eq_some_iff.mp this).1
          simp only [List.length_zip] at h1; omega
        simp only [List.mem_map] at hop
        obtain ⟨⟨Rt, os⟩, hRt_mem, rfl⟩ := hop
        have ⟨hRt_in, blkR, hgR, htermR, hosl⟩ : Rt ∈ R.returns ∧ ∃ blkR, g.block? Rt = some blkR ∧
            blkR.term = .base (.ret os) ∧ os.length = R.rs.length := by
          obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hRt_mem
          have hjr : j < R.returns.length := by have := hrets.length_eq; omega
          have hfa := (List.forall₂_iff_get.mp hrets).2 j hjr hj
          simp only [List.get_eq_getElem, hje] at hfa
          obtain ⟨h1, h2⟩ := hfa
          exact ⟨h1 ▸ List.getElem_mem hjr, h1 ▸ h2⟩
        obtain ⟨zR, hzR⟩ := Option.isSome_iff_exists.mp (hco.mapped Rt hRt_in)
        have hnuR : nu R.blks Rt = zR := by simp [nu, hzR]
        have hrop : inR zR := by rw [← hnuR]; exact ((mkDomTree_reach hnd' ..).mp hrop').2
        have hRt_g : Rg Rt := by
          rcases hrop with hxf' | he | ⟨u', hu', he⟩
          · have := hRf_lt zR hxf'; have := nu_lo hok.bfresh (hco.mapped Rt hRt_in); omega
          · exact absurd (hnuR.trans he) (by
              intro h; have hin : inDst R.blks zR = true := inDst_of_runMap hzR
              rw [he, hok.cfresh.2] at hin; cases hin)
          · have heq := nu_inj hok.bfresh (hco.mapped Rt hRt_in) (callee_path_copied hok heg₀ hu'.choose_spec).1 (hnuR.trans he)
            exact heq ▸ hu'
        have hRtm_g : blkR ∈ g.blocks := List.mem_of_find?_eq_some hgR
        have hRtid : blkR.id = Rt := by simpa using List.find?_some hgR
        have hRtr := (callee_path_copied hok heg₀ hRt_g.choose_spec).2.1
        obtain ⟨-, -, htmR⟩ := Steps.ssa_block (hPreWith_ssa hok.hpg) (List.mem_map_of_mem hRtm_g)
          (by show (Tg.reach.find? blkR.id).isSome = true; rw [hRtid]; exact hRtr)
        have ho_mem : os.getD i (.imm 0 0) ∈ os := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have huo : Steps.useOkE (Steps.defsOf g.skel) Tg Rt blkR.skel.body.length (os.getD i (.imm 0 0)) = true := by
          have := htmR _ (by simp only [H.HBlock.skel, htermR, HTerm.skel, Term.args]; exact ho_mem)
          simpa [H.HBlock.skel, hRtid] using this
        rw [hnuR]
        exact copy_op_phiUseOkE hok hbd hcnd rfl hrb_f (runPairs_of_runMap hzR)
          (fun d ha => hanc_T' ((hanc_f_caller ha hRf_b).trans (hnuR ▸ hanc_b_copy hRt_g))
            (.inr (.inr ⟨Rt, hRt_g, hnuR.symm⟩)))
          (fun d ha => by
            obtain ⟨bs', hp', -⟩ := path_prefix hRt_g.choose_spec (Steps.DomTree.dominates hvg hgesk hRt_g.choose_spec ha)
            exact ⟨(callee_path_copied hok heg₀ hp').1,
              hanc_T' (hnuR ▸ hanc_g_copy ha hRt_g) (.inr (.inr ⟨Rt, hRt_g, hnuR.symm⟩))⟩)
          (phiUseOkE_of_useOkE_end huo)
      · -- `R.C`'s body (`R.post.map (HStmt.mapOps R.sub)`)
        simp only [H.HBlock.skel, Raw.C, List.getElem?_map, Option.map_eq_some_iff] at hs ⊢
        obtain ⟨s₁, ⟨s₀, hs₀, rfl⟩, rfl⟩ := hs
        simp only [HStmt.mapOps, HInst.skel_args_mapOps, List.mem_map] at ho
        obtain ⟨o₀, ho₀, rfl⟩ := ho
        have hgetb : R.b.body[R.pre.length + 1 + k]? = some s₀ := hok.post_get hs₀
        exact hsub_C (hbdb (R.pre.length + 1 + k) ⟨s₀.dsts, s₀.inst.skel⟩ (by simp [List.getElem?_map, hgetb]) o₀ ho₀)
      · -- `R.C`'s terminator (`R.b.term.mapOps R.sub`)
        simp only [H.HBlock.skel, Raw.C, HTerm.skel_args_mapOps, List.mem_map, List.length_map] at ho ⊢
        obtain ⟨o₀, ho₀, rfl⟩ := ho
        have huo := htmb o₀ ho₀
        simp only [H.HBlock.skel, List.length_map, hok.len_b] at huo
        exact hsub_C huo
    · -- Copied block `nu R.blks u` (`u ∈ Rg`) — 1 call to `copy_block_ssa_all`!
      obtain ⟨hu_m, hgur, -, -, -⟩ := callee_path_copied hok heg₀ hug.choose_spec
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hu_m
      have hnuz : nu R.blks u = z := by simp [nu, hz]
      obtain ⟨cp, hcp, blk', hgb', hcok', rfl⟩ := forall₂_left_mem hok.copies (runPairs_of_runMap hz)
      have hblk_eq : blk = (copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c z blk').skel := by
        have h1 := Steps.block?_of_mem hnd' hblk
        have h2 := Steps.block?_of_mem hnd'
          (List.mem_map_of_mem (f := H.HBlock.skel) (hok.mem_blocks_iff.mpr (.inr (.inr (.inl hcp)))))
        have hid2 : (copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c z blk').skel.id = blk.id := by
          simp [H.HBlock.skel, copyBlock, ← hnuz, ← hbu]
        rw [hid2] at h2; rw [h1] at h2; exact Option.some.inj h2
      subst hblk_eq
      refine copy_block_ssa_all hok hbd hcnd rfl hrb_f (runPairs_of_runMap hz) hgb' hcok' hgur
        (fun u' z' huz' hzr' d ha => ?_) (fun u' z' huz' hzr' => ?_) hrb'
      · have hrm' := runMap_of_mem_runPairs hbd huz'
        have hnu' : nu R.blks u' = z' := by simp [nu, hrm']
        have hr' : inR z' := ((mkDomTree_reach hnd' ..).mp hzr').2
        have hRg' : Rg u' := by
          rcases hr' with hxf' | he | ⟨u'', hu'', he⟩
          · have := hRf_lt z' hxf'; have := nu_lo hok.bfresh (x := u') (by simp [hrm']); omega
          · have hin : inDst R.blks z' = true := inDst_of_runMap hrm'
            rw [he, hok.cfresh.2] at hin; cases hin
          · have heq := nu_inj hok.bfresh (by simp [hrm']) (callee_path_copied hok heg₀ hu''.choose_spec).1 (hnu'.trans he)
            exact heq ▸ hu''
        rw [← hnu']
        exact hanc_T' ((hanc_f_caller ha hRf_b).trans (hanc_b_copy hRg')) (.inr (.inr ⟨u', hRg', rfl⟩))
      · have hrm' := runMap_of_mem_runPairs hbd huz'
        have hnu' : nu R.blks u' = z' := by simp [nu, hrm']
        have hr' : inR z' := ((mkDomTree_reach hnd' ..).mp hzr').2
        have hRg' : Rg u' := by
          rcases hr' with hxf' | he | ⟨u'', hu'', he⟩
          · have := hRf_lt z' hxf'; have := nu_lo hok.bfresh (x := u') (by simp [hrm']); omega
          · have hin : inDst R.blks z' = true := inDst_of_runMap hrm'
            rw [he, hok.cfresh.2] at hin; cases hin
          · have heq := nu_inj hok.bfresh (by simp [hrm']) (callee_path_copied hok heg₀ hu''.choose_spec).1 (hnu'.trans he)
            exact heq ▸ hu''
        refine ⟨(callee_path_copied hok heg₀ hRg'.choose_spec).2.1, fun d ha => ?_⟩
        obtain ⟨bs', hp', -⟩ := path_prefix hRg'.choose_spec (Steps.DomTree.dominates hvg hgesk hRg'.choose_spec ha)
        refine ⟨(callee_path_copied hok heg₀ hp').1, ?_⟩
        rw [← hnu']
        exact hanc_T' (hanc_g_copy ha hRg') (.inr (.inr ⟨u', hRg', rfl⟩))
  have hv' : T'.valid F' = true := hvalid.1
  exact ⟨T', by simp [hPreWith_eq, hcfg', hv', hssa']⟩

/-- Deleting blocks `D` (not containing the entry) from `f₀` preserves `∃ T', hPreWith f'.skel T' = true`
    whenever `f₀` has a valid `DomTree` and no surviving block jumps into `D` (`noDanglingSuccs f' = true`). -/
theorem deleteBlocks_preserves_hPreWith {f₀ : HFunc} {T₀ : Steps.DomTree} {D : List Nat}
    (hp₀ : hPreWith f₀.skel T₀ = true)
    (heD : ∀ e, f₀.blocks.head? = some e → D.contains e.id = false)
    (hndang : noDanglingSuccs { f₀ with blocks := deleteBlocks f₀.blocks D } = true) :
    ∃ T', hPreWith { f₀ with blocks := deleteBlocks f₀.blocks D }.skel T' = true := by
  classical
  set f' : HFunc := { f₀ with blocks := deleteBlocks f₀.blocks D }
  set F₀ : Func := f₀.skel
  set F' : Func := f'.skel
  obtain ⟨ef, hef, hefphi, hfnd, hfblk⟩ := cfgOk_spec (hPreWith_cfgOk hp₀)
  rw [skel_blocks, List.head?_map] at hef
  obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp hef
  have he₀phi : e₀.phis = [] := by simpa [H.HBlock.skel] using hefphi
  have hvf := hPreWith_valid hp₀
  have hssa₀ := hPreWith_ssa hp₀
  have hfndB : (f₀.blocks.map (·.id)).Nodup := by
    rw [skel_blocks, List.map_map] at hfnd
    simpa [H.HBlock.skel, Function.comp_def] using hfnd
  let keep : HBlock → Operand × Nat → Bool := fun B q =>
    !(D.contains q.2 && (((f₀.blocks.find? (·.id == q.2)).map (·.term.succs)).getD []).contains B.id)
  have hf'blks : f'.blocks = (f₀.blocks.filter fun B => !D.contains B.id).map (prune keep) := rfl
  have hhead' : f'.blocks.head? = some (prune keep e₀) := by
    cases hfb : f₀.blocks with
    | nil => simp [hfb] at he₀
    | cons b bs =>
      simp only [hfb, List.head?_cons, Option.some.injEq] at he₀
      subst he₀
      have he0D : D.contains b.id = false := heD b (by simp [hfb])
      rw [hf'blks, hfb, List.filter_cons_of_pos (by rw [he0D]; rfl)]
      rfl
  have hmem_f' : ∀ {B' : HBlock}, B' ∈ f'.blocks ↔
      ∃ B ∈ f₀.blocks, D.contains B.id = false ∧ B' = prune keep B := by
    intro B'
    rw [hf'blks, List.mem_map]
    constructor
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨hBm, hBD⟩ := List.mem_filter.mp hB
      exact ⟨B, hBm, by simpa using hBD, rfl⟩
    · rintro ⟨B, hBm, hBD, rfl⟩
      exact ⟨B, List.mem_filter.mpr ⟨hBm, by rw [hBD]; rfl⟩, rfl⟩
  have hndB' : (f'.blocks.map (·.id)).Nodup := by
    have hmap : f'.blocks.map (·.id) = (f₀.blocks.filter fun B => !D.contains B.id).map (·.id) := by
      rw [hf'blks, List.map_map]; exact List.map_congr_left fun _ _ => rfl
    rw [hmap]
    exact hfndB.sublist ((List.filter_sublist).map _)
  have hnd' : (F'.blocks.map (·.id)).Nodup := by
    rw [skel_blocks, List.map_map]
    simpa [H.HBlock.skel, Function.comp_def] using hndB'
  have hfind₀ : ∀ {B : HBlock}, B ∈ f₀.blocks → f₀.blocks.find? (·.id == B.id) = some B := fun {B} hB =>
    block_of_mem hp₀ hB
  have hclosed : ∀ B ∈ f₀.blocks, D.contains B.id = false → ∀ t ∈ B.term.succs,
      D.contains t = false ∧ ∃ Bt ∈ f'.blocks, Bt.id = t := by
    intro B hB hBD t ht
    have hB' : prune keep B ∈ f'.blocks := hmem_f'.mpr ⟨B, hB, hBD, rfl⟩
    have hnd1 := List.all_eq_true.mp hndang (prune keep B) hB'
    have hnd2 := List.all_eq_true.mp hnd1 t ht
    obtain ⟨Bt, hBt, hBtid⟩ := (ofListBy_find?_isSome (·.id) f'.blocks t).mp hnd2
    obtain ⟨Bt₀, -, hBtD, rfl⟩ := hmem_f'.mp hBt
    have htid : Bt₀.id = t := hBtid
    exact ⟨htid ▸ hBtD, prune keep Bt₀, hBt, hBtid⟩
  have hcfg' : F'.cfgOk = true := by
    refine cfgOk_intro (e := (prune keep e₀).skel) (by rw [skel_blocks, List.head?_map, hhead']; rfl)
      (by simp [H.HBlock.skel, prune, he₀phi]) hnd' ?_ ?_
    · intro b hb t ht
      rw [skel_blocks, List.mem_map] at hb
      obtain ⟨B', hB', rfl⟩ := hb
      obtain ⟨B, hB, hBD, rfl⟩ := hmem_f'.mp hB'
      have ht' : t ∈ B.term.succs := by simpa [H.HBlock.skel, prune, skel_succs] using ht
      have hne := ((hfblk B.skel (List.mem_map_of_mem hB)).1 t (by simpa [H.HBlock.skel, skel_succs] using ht')).1
      obtain ⟨-, Bt, hBt, hBtid⟩ := hclosed B hB hBD t ht'
      exact ⟨hne, Bt.skel, List.mem_map_of_mem hBt, hBtid⟩
    · intro b hb phi hφ
      rw [skel_blocks, List.mem_map] at hb
      obtain ⟨B', hB', rfl⟩ := hb
      obtain ⟨B, hB, hBD, rfl⟩ := hmem_f'.mp hB'
      simp only [H.HBlock.skel, prune, List.mem_map] at hφ
      obtain ⟨φ₀, hφ₀, rfl⟩ := hφ
      obtain ⟨hndφ, hiffφ⟩ := (hfblk B.skel (List.mem_map_of_mem hB)).2 φ₀ hφ₀
      refine ⟨hndφ.sublist (List.filter_sublist.map _), fun p => ?_⟩
      constructor
      · intro hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨hqm, hqk⟩ := List.mem_filter.mp hq
        obtain ⟨bp, hbp, hbpid, hbps⟩ := (hiffφ q.2).mp (List.mem_map_of_mem hqm)
        rw [skel_blocks, List.mem_map] at hbp
        obtain ⟨Bp, hBp, rfl⟩ := hbp
        have hBpid : Bp.id = q.2 := hbpid
        have hBps : B.id ∈ Bp.term.succs := by simpa [H.HBlock.skel, skel_succs] using hbps
        have hfp : f₀.blocks.find? (·.id == q.2) = some Bp := hBpid ▸ hfind₀ hBp
        have hnotD : D.contains q.2 = false := by
          cases hDq : D.contains q.2 with
          | false => rfl
          | true =>
            dsimp only [keep] at hqk
            rw [hDq, hfp] at hqk
            simp at hqk
            exact absurd hBps hqk
        exact ⟨(prune keep Bp).skel, List.mem_map_of_mem (hmem_f'.mpr ⟨Bp, hBp, hBpid ▸ hnotD, rfl⟩), hBpid,
          by simpa [H.HBlock.skel, prune, skel_succs] using hBps⟩
      · rintro ⟨bp, hbp, hbpid, hbps⟩
        rw [skel_blocks, List.mem_map] at hbp
        obtain ⟨Bp', hBp', rfl⟩ := hbp
        obtain ⟨Bp, hBp, hBpD, rfl⟩ := hmem_f'.mp hBp'
        have hBpid : Bp.id = p := hbpid
        have hBps : B.id ∈ Bp.term.succs := by simpa [H.HBlock.skel, prune, skel_succs] using hbps
        have hpm := (hiffφ p).mpr ⟨Bp.skel, List.mem_map_of_mem hBp, hBpid,
          by simpa [H.HBlock.skel, skel_succs] using hBps⟩
        obtain ⟨q, hqm, hq2⟩ := List.mem_map.mp hpm
        refine List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hqm, ?_⟩, hq2⟩
        dsimp only [keep]
        rw [hq2, ← hBpid, hBpD]; rfl
  have hesk₀ : F₀.blocks.head? = some e₀.skel := skel_head f₀ he₀
  have hesk' : F'.blocks.head? = some (prune keep e₀).skel := skel_head f' hhead'
  let inR : Nat → Prop := fun x => ∃ bs, Steps.Path F₀ e₀.id x bs
  have hinR_notD : ∀ {x bs}, Steps.Path F₀ e₀.id x bs → D.contains x = false := by
    intro x bs hp
    induction hp with
    | start => exact heD e₀ he₀
    | @edge u v _ _ hedge ih =>
      obtain ⟨blk, hblk, hsucc⟩ := hedge
      have hblm : blk ∈ F₀.blocks := List.mem_of_find?_eq_some hblk
      have hblid : blk.id = u := by simpa using List.find?_some hblk
      rw [skel_blocks, List.mem_map] at hblm
      obtain ⟨B, hB, rfl⟩ := hblm
      have hBid : B.id = u := hblid
      have hBD : D.contains B.id = false := hBid ▸ ih
      exact (hclosed B hB hBD v (by simpa [H.HBlock.skel, skel_succs] using hsucc)).1
  have hinR_mem : ∀ x, inR x → ∃ blk ∈ F'.blocks, blk.id = x := by
    intro x ⟨bs, hp⟩
    have hnotD : D.contains x = false := hinR_notD hp
    have hmem₀ : ∃ B ∈ f₀.blocks, B.id = x := by
      cases hp with
      | start => exact ⟨e₀, List.mem_of_mem_head? he₀, rfl⟩
      | edge _ hedge =>
        obtain ⟨blk, hblk, hsucc⟩ := hedge
        obtain ⟨bt, hbt, hbtid⟩ := ((hfblk blk (List.mem_of_find?_eq_some hblk)).1 x hsucc).2
        rw [skel_blocks, List.mem_map] at hbt
        obtain ⟨Bt, hBt, rfl⟩ := hbt
        exact ⟨Bt, hBt, hbtid⟩
    obtain ⟨B, hB, hBid⟩ := hmem₀
    exact ⟨(prune keep B).skel, List.mem_map_of_mem (hmem_f'.mpr ⟨B, hB, hBid ▸ hnotD, rfl⟩), hBid⟩
  obtain ⟨pe₀, hpe₀, hst⟩ := valid_step_facts hvf hesk₀
  have hpe₀' : T₀.post.find? e₀.id = some pe₀ := hpe₀
  have hclosed_dom : ∀ u v, inR u → T₀.idom.find? u = some v → inR v := by
    intro u v ⟨bs, hp⟩ huv
    have hvmem : v ∈ bs := Steps.DomTree.dominates hvf hesk₀ hp (.step huv .refl)
    obtain ⟨bs', hp', -⟩ := path_prefix hp hvmem
    exact ⟨bs', hp'⟩
  let T' := mkDomTree F' inR (fun x => T₀.idom.find? x) (fun x => (T₀.post.find? x).getD 0)
    ((T₀.post.find? (prune keep e₀).skel.id).getD 0)
  have hvalid := mkDomTree_valid hesk' hnd' inR (fun x => T₀.idom.find? x)
    (fun x => (T₀.post.find? x).getD 0) ⟨[e₀.id], .start⟩ (Steps.DomTree.valid_entry_core hvf hesk₀).2
    (fun blk hblk hrb hne => by
      rw [skel_blocks, List.mem_map] at hblk
      obtain ⟨B', hB', rfl⟩ := hblk
      obtain ⟨B, hB, -, rfl⟩ := hmem_f'.mp hB'
      have hrt := path_reach hvf hesk₀ hrb.choose_spec
      obtain ⟨d, kb, kd, hid, hkb, hkd, -, hdm, hlt, hle⟩ :=
        hst B.skel (List.mem_map_of_mem hB) hrt hne
      have hd_inR : inR d := hclosed_dom B.id d hrb hid
      obtain ⟨bd, hbd, hbdid⟩ := hinR_mem d hd_inR
      have hkb' : T₀.post.find? B.id = some kb := hkb
      have hkd' : T₀.post.find? d = some kd := hkd
      exact ⟨d, hid, ⟨bd, hbd, hbdid⟩, hd_inR,
        by show (T₀.post.find? B.id).getD 0 < (T₀.post.find? d).getD 0; rw [hkb', hkd']; exact hlt,
        by show (T₀.post.find? d).getD 0 ≤ (T₀.post.find? e₀.id).getD 0; rw [hkd', hpe₀']; exact hle⟩)
    (fun blk hblk hrb b hb => by
      rw [skel_blocks, List.mem_map] at hblk
      obtain ⟨B', hB', rfl⟩ := hblk
      obtain ⟨B, hB, -, rfl⟩ := hmem_f'.mp hB'
      have hedge : Steps.Edge F₀ B.id b :=
        ⟨B.skel, Steps.block?_of_mem hfnd (List.mem_map_of_mem hB), by simpa [H.HBlock.skel, prune] using hb⟩
      have hrb' : inR b := ⟨b :: hrb.choose, .edge hrb.choose_spec hedge⟩
      refine ⟨hinR_mem b hrb', hrb', ?_⟩
      by_cases hbe : b = e₀.id
      · exact .inl hbe
      · right
        have hrt := path_reach hvf hesk₀ hrb.choose_spec
        obtain ⟨d, hid, hanc⟩ := Steps.DomTree.valid_edge_ne hvf hesk₀ hrt hedge hbe
        refine ⟨d, hid, .inr (anc_lift hclosed_dom (fun u v hu huv => ?_) hanc hrb)⟩
        rw [mkDomTree_idom hnd']; simp [hinR_mem u hu, hu, huv])
  have hanc' : ∀ {d x}, T₀.Anc d x → inR x → T'.anc d x = true := fun {d x} ha hx =>
    hvalid.2 (anc_lift hclosed_dom (fun u v hu huv => by
      rw [mkDomTree_idom hnd']; simp [hinR_mem u hu, hu, huv]) ha hx) (hinR_mem x hx) hx
  have hdef_sub : (Steps.defList F').Sublist (Steps.defList F₀) := by
    unfold Steps.defList
    have hparams : F'.params = F₀.params := rfl
    rw [hparams]
    refine List.Sublist.append (List.Sublist.refl _) ?_
    have hfm : ∀ bs : List HBlock,
        ((bs.filter fun B => !D.contains B.id).map fun B => (prune keep B).skel).flatMap
          (fun b => b.phis.map (fun phi => (phi.dst, Steps.Def.phi b.id)) ++
            (b.body.zipIdx.flatMap fun p => p.1.dsts.map (fun d => (d.1, Steps.Def.stmt b.id p.2))))
        = (bs.filter fun B => !D.contains B.id).flatMap
          (fun B => B.skel.phis.map (fun phi => (phi.dst, Steps.Def.phi B.skel.id)) ++
            (B.skel.body.zipIdx.flatMap fun p => p.1.dsts.map (fun d => (d.1, Steps.Def.stmt B.skel.id p.2)))) := by
      intro bs
      rw [List.flatMap_map]
      congr 1; funext B
      simp only [H.HBlock.skel, prune, List.map_map, Function.comp_def]
    have hfm₀ : F₀.blocks.flatMap
        (fun b => b.phis.map (fun phi => (phi.dst, Steps.Def.phi b.id)) ++
          (b.body.zipIdx.flatMap fun p => p.1.dsts.map (fun d => (d.1, Steps.Def.stmt b.id p.2))))
        = f₀.blocks.flatMap
          (fun B => B.skel.phis.map (fun phi => (phi.dst, Steps.Def.phi B.skel.id)) ++
            (B.skel.body.zipIdx.flatMap fun p => p.1.dsts.map (fun d => (d.1, Steps.Def.stmt B.skel.id p.2)))) := by
      rw [skel_blocks, List.flatMap_map]
    rw [show F'.blocks = (f₀.blocks.filter fun B => !D.contains B.id).map fun B => (prune keep B).skel by
      rw [skel_blocks, hf'blks, List.map_map]; rfl]
    rw [hfm, hfm₀]
    exact List.filter_sublist.flatMap _
  have hdef_nd₀ : ((Steps.defList F₀).map (·.1)).Nodup :=
    Steps.distinct_nodup (by rw [Steps.ssa_eq_old] at hssa₀; simp only [Bool.and_eq_true] at hssa₀; exact hssa₀.1.1)
  have hdef_nd' : ((Steps.defList F').map (·.1)).Nodup := hdef_nd₀.sublist (hdef_sub.map _)
  have hdef_agree : ∀ {v : Nat} {d : Steps.Def}, (Steps.defsOf F₀).find? v = some d →
      (match d with | .param => True | .phi b => inR b | .stmt b _ => inR b) →
      (Steps.defsOf F').find? v = some d := by
    intro v d hd hcond
    rw [Steps.defsOf, Steps.NatMap.find?_ofList] at hd ⊢
    have hmem₀ := Steps.mem_of_lookup hd
    have hmem' : (v, d) ∈ Steps.defList F' := by
      unfold Steps.defList at hmem₀ ⊢
      rcases List.mem_append.mp hmem₀ with hp | hb
      · exact List.mem_append_left _ hp
      · apply List.mem_append_right
        obtain ⟨blk, hblk, hbd⟩ := List.mem_flatMap.mp hb
        rw [skel_blocks, List.mem_map] at hblk
        obtain ⟨B, hB, rfl⟩ := hblk
        have hBid_inR : inR B.id := by
          rcases List.mem_append.mp hbd with hph | hst'
          · obtain ⟨φ, -, hpeq⟩ := List.mem_map.mp hph
            cases hpeq; exact hcond
          · obtain ⟨p, -, hpeq⟩ := List.mem_flatMap.mp hst'
            obtain ⟨dd, -, hddeq⟩ := List.mem_map.mp hpeq
            cases hddeq; exact hcond
        have hnotD : D.contains B.id = false := hinR_notD hBid_inR.choose_spec
        refine List.mem_flatMap.mpr ⟨(prune keep B).skel,
          List.mem_map_of_mem (hmem_f'.mpr ⟨B, hB, hnotD, rfl⟩), ?_⟩
        rcases List.mem_append.mp hbd with hph | hst'
        · apply List.mem_append_left
          obtain ⟨φ, hφ, hpeq⟩ := List.mem_map.mp hph
          exact List.mem_map.mpr ⟨{ φ with incoming := φ.incoming.filter (keep B) },
            List.mem_map_of_mem hφ, hpeq⟩
        · apply List.mem_append_right; simpa [H.HBlock.skel, prune] using hst'
    exact lookup_of_nodup_map hdef_nd' hmem'
  have hssa' : Steps.ssa F' T' = true := by
    refine ssa_intro hdef_nd' rfl fun blk hblk hrb' => ?_
    have hrb : inR blk.id := ((mkDomTree_reach hnd' ..).mp hrb').2
    rw [skel_blocks, List.mem_map] at hblk
    obtain ⟨B', hB', rfl⟩ := hblk
    obtain ⟨B, hB, -, rfl⟩ := hmem_f'.mp hB'
    have hrt₀ : (T₀.reach.find? B.id).isSome = true := path_reach hvf hesk₀ hrb.choose_spec
    obtain ⟨hphis₀, hbody₀, hterm₀⟩ := Steps.ssa_block hssa₀ (List.mem_map_of_mem hB) hrt₀
    have huse : ∀ {k : Nat} {o : Operand}, Steps.useOkE (Steps.defsOf F₀) T₀ B.id k o = true →
        Steps.useOkE (Steps.defsOf F') T' B.id k o = true := fun {k o} hu => by
      cases o with
      | imm _ _ => rfl
      | var x =>
        unfold Steps.useOkE at hu ⊢
        dsimp only at hu ⊢
        cases hd : (Steps.defsOf F₀).find? x with
        | none => rw [hd] at hu; cases hu
        | some d =>
          rw [hd] at hu
          cases d with
          | param => rw [hdef_agree hd trivial]
          | phi b =>
            by_cases hbb : b = B.id
            · subst hbb
              rw [hdef_agree hd hrb]
              simp
            · simp only [show (b == B.id) = false by simpa using hbb,
                show (b != B.id) = true by simpa using hbb, Bool.false_or, Bool.true_and] at hu
              have ha : T₀.Anc b B.id := Steps.DomTree.ancE_sound_of_check (Steps.ssa_euler hssa₀) hu
              have hbinR : inR b := by
                obtain ⟨bs, hp⟩ := hrb
                obtain ⟨bs', hp', -⟩ := path_prefix hp (Steps.DomTree.dominates hvf hesk₀ hp ha)
                exact ⟨bs', hp'⟩
              rw [hdef_agree hd hbinR]
              simp only [show (b == B.id) = false by simpa using hbb,
                show (b != B.id) = true by simpa using hbb, Bool.false_or, Bool.true_and]
              exact hanc' ha hrb
          | stmt b j =>
            by_cases hbb : b = B.id
            · subst hbb
              rw [hdef_agree hd hrb]
              simpa using hu
            · simp only [show (b == B.id) = false by simpa using hbb,
                show (b != B.id) = true by simpa using hbb, Bool.false_and, Bool.false_or, Bool.true_and] at hu
              have ha : T₀.Anc b B.id := Steps.DomTree.ancE_sound_of_check (Steps.ssa_euler hssa₀) hu
              have hbinR : inR b := by
                obtain ⟨bs, hp⟩ := hrb
                obtain ⟨bs', hp', -⟩ := path_prefix hp (Steps.DomTree.dominates hvf hesk₀ hp ha)
                exact ⟨bs', hp'⟩
              rw [hdef_agree hd hbinR]
              simp only [show (b == B.id) = false by simpa using hbb,
                show (b != B.id) = true by simpa using hbb, Bool.false_and, Bool.false_or, Bool.true_and]
              exact hanc' ha hrb
    refine ⟨fun phi hφ op hop hrop' => ?_, fun k s hs o ho => huse (hbody₀ k s hs o ho),
      fun o ho => huse (hterm₀ o ho)⟩
    have hrp : inR op.2 := ((mkDomTree_reach hnd' ..).mp hrop').2
    have hrp₀ : (T₀.reach.find? op.2).isSome = true := path_reach hvf hesk₀ hrp.choose_spec
    simp only [H.HBlock.skel, prune, List.mem_map] at hφ
    obtain ⟨φ₀, hφ₀, rfl⟩ := hφ
    have hop₀ : op ∈ φ₀.incoming := (List.mem_filter.mp hop).1
    have hu := hphis₀ φ₀ hφ₀ op hop₀ hrp₀
    cases h1 : op.1 with
    | imm _ _ => rfl
    | var x =>
      rw [h1] at hu
      unfold Steps.phiUseOkE at hu ⊢
      dsimp only at hu ⊢
      cases hd : (Steps.defsOf F₀).find? x with
      | none => rw [hd] at hu; cases hu
      | some d =>
        rw [hd] at hu
        cases d with
        | param => rw [hdef_agree hd trivial]
        | phi b =>
          have ha : T₀.Anc b op.2 := Steps.DomTree.ancE_sound_of_check (Steps.ssa_euler hssa₀) hu
          have hbinR : inR b := by
            obtain ⟨bs, hp⟩ := hrp
            obtain ⟨bs', hp', -⟩ := path_prefix hp (Steps.DomTree.dominates hvf hesk₀ hp ha)
            exact ⟨bs', hp'⟩
          rw [hdef_agree hd hbinR]
          exact hanc' ha hrp
        | stmt b j =>
          have ha : T₀.Anc b op.2 := Steps.DomTree.ancE_sound_of_check (Steps.ssa_euler hssa₀) hu
          have hbinR : inR b := by
            obtain ⟨bs, hp⟩ := hrp
            obtain ⟨bs', hp', -⟩ := path_prefix hp (Steps.DomTree.dominates hvf hesk₀ hp ha)
            exact ⟨bs', hp'⟩
          rw [hdef_agree hd hbinR]
          exact hanc' ha hrp
  have hv' : T'.valid F' = true := hvalid.1
  exact ⟨T', by simp [hPreWith_eq, hcfg', hv', hssa']⟩

/-- Preservation of `hPreWith` across any `full` site with a continuation (`s.cont.isSome = true`). -/
theorem full_preserves_hPreWith {structs : List (String × List Ty)} {f g f' : HFunc}
    {Tf Tg : Steps.DomTree} {s : InlineSite}
    (hpf : hPreWith f.skel Tf = true) (hpg : hPreWith g.skel Tg = true)
    (hcond : (s.cont.isSome || noDanglingSuccs f') = true) (hf : full structs f g s = .ok f') :
    ∃ Tf', hPreWith f'.skel Tf' = true := by
  classical
  obtain ⟨R, hok, -, hbd, hrnd, hcnd, hcases⟩ := full_rawW hpf hpg hf
  obtain ⟨ef, hef, -, -, -⟩ := cfgOk_spec (hPreWith_cfgOk hpf)
  rw [skel_blocks, List.head?_map] at hef
  obtain ⟨e₀, he₀, -⟩ := Option.map_eq_some_iff.mp hef
  obtain ⟨eg₀, heg₀, -⟩ := hok.entry
  have hraw : ∃ T₀, hPreWith (fraw f R).skel T₀ = true := by
    by_cases hreach_b : ∃ bs, Steps.Path f.skel e₀.id R.b.id bs
    · by_cases hsome_ret : ∃ u ∈ R.returns, ∃ bs, Steps.Path g.skel eg₀.id u bs
      · have hRc : R.cont.isSome = true := by
          rcases hok.cont with ⟨-, hrnil, -⟩ | ⟨hcs, -⟩
          · obtain ⟨u, hu, -⟩ := hsome_ret; rw [hrnil] at hu; cases hu
          · simp [hcs]
        exact full_pres_case3 hok hbd hrnd hcnd hRc he₀ heg₀ hreach_b hsome_ret
      · exact full_pres_case2 hok hbd hrnd hcnd he₀ heg₀ hreach_b (fun u hu hgu => hsome_ret ⟨u, hu, hgu⟩)
    · exact full_pres_case1 hok hbd hrnd hcnd he₀ hreach_b
  rcases hcases with ⟨-, -, rfl⟩ | ⟨hcn, D, hD, rfl⟩
  · exact hraw
  · simp only [hcn, Option.isSome_none, Bool.false_or] at hcond
    obtain ⟨T₀, hT₀⟩ := hraw
    exact deleteBlocks_preserves_hPreWith hT₀ hD hcond

/-! ## Section 6: `simple` and `rebuild` preserve `hPreWith` -/

theorem domTree_valid_of_same_cfg {F₁ F₂ : Func} {T : Steps.DomTree}
    (hhead : F₂.blocks.head?.map (·.id) = F₁.blocks.head?.map (·.id))
    (hids : F₂.blocks.map (fun b => (b.id, b.term.succs)) = F₁.blocks.map (fun b => (b.id, b.term.succs)))
    (hv : T.valid F₁ = true) : T.valid F₂ = true := by
  have hlen : F₂.blocks.length = F₁.blocks.length := by
    have := congrArg List.length hids; simpa using this
  have hsucc : Steps.succMap F₂ = Steps.succMap F₁ := by
    unfold Steps.succMap; rw [hids]
  have hids_only : F₂.blocks.map (·.id) = F₁.blocks.map (·.id) := by
    have := congrArg (List.map (·.1)) hids
    simpa [List.map_map, Function.comp_def] using this
  unfold Steps.DomTree.valid at hv ⊢
  rw [hsucc, hlen]
  cases h1 : F₁.blocks.head? with
  | none => rw [h1] at hv; cases hv
  | some e₁ =>
    cases h2 : F₂.blocks.head? with
    | none => rw [h1, h2] at hhead; cases hhead
    | some e₂ =>
      rw [h1] at hv
      rw [h1, h2] at hhead
      simp only [Option.map_some, Option.some.injEq] at hhead
      dsimp only at hv ⊢
      rw [hhead]
      simp only [Bool.and_eq_true] at hv ⊢
      refine ⟨hv.1, ?_⟩
      cases hpe : T.post.find? e₁.id with
      | none => rw [hpe] at hv; cases hv.2
      | some pe =>
        rw [hpe] at hv
        dsimp only at hv ⊢
        simp only [List.all_eq_true] at hv ⊢
        intro blk hblk
        have hmem : blk.id ∈ F₁.blocks.map (·.id) := by rw [← hids_only]; exact List.mem_map_of_mem hblk
        obtain ⟨blk₁, hblk₁, hid₁⟩ := List.mem_map.mp hmem
        have := hv.2 blk₁ hblk₁
        rwa [hid₁] at this

theorem cfgOk_of_same_cfg {F₁ F₂ : Func}
    (hhead : F₂.blocks.head?.map (fun b => (b.id, b.phis.isEmpty)) = F₁.blocks.head?.map (fun b => (b.id, b.phis.isEmpty)))
    (hsuccs : F₂.blocks.map (fun b => (b.id, b.term.succs)) = F₁.blocks.map (fun b => (b.id, b.term.succs)))
    (hphis : F₂.blocks.map (fun b => (b.id, b.phis.map (fun φ => φ.incoming.map (·.2)))) =
             F₁.blocks.map (fun b => (b.id, b.phis.map (fun φ => φ.incoming.map (·.2)))))
    (hc : F₁.cfgOk = true) : F₂.cfgOk = true := by
  have hids : F₂.blocks.map (·.id) = F₁.blocks.map (·.id) := by
    have := congrArg (List.map (·.1)) hsuccs; simpa [List.map_map, Function.comp_def] using this
  obtain ⟨e₁, he₁, he₁phi, hnd₁, hblk₁⟩ := cfgOk_spec hc
  cases he₂ : F₂.blocks.head? with
  | none => rw [he₁, he₂] at hhead; cases hhead
  | some e₂ =>
    rw [he₁, he₂] at hhead
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, he₁phi, List.isEmpty_nil,
      List.isEmpty_iff] at hhead
    obtain ⟨he_id, he₂phi⟩ := hhead
    have hnd₂ : (F₂.blocks.map (·.id)).Nodup := hids ▸ hnd₁
    have hsucc_eq : ∀ b₂ ∈ F₂.blocks, ∃ b₁ ∈ F₁.blocks, b₂.id = b₁.id ∧ b₂.term.succs = b₁.term.succs ∧
        b₂.phis.map (fun φ => φ.incoming.map (·.2)) = b₁.phis.map (fun φ => φ.incoming.map (·.2)) := by
      intro b₂ hb₂
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb₂
      have hlen : F₂.blocks.length = F₁.blocks.length := by
        have := congrArg List.length hids; simpa using this
      have hs_i := congrArg (·[i]?) hsuccs
      have hp_i := congrArg (·[i]?) hphis
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi),
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs_i hp_i
      exact ⟨F₁.blocks[i]'(hlen ▸ hi), List.getElem_mem _, hs_i.1, hs_i.2, hp_i.2⟩
    have hsucc_eq' : ∀ b₁ ∈ F₁.blocks, ∃ b₂ ∈ F₂.blocks, b₂.id = b₁.id ∧ b₂.term.succs = b₁.term.succs := by
      intro b₁ hb₁
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb₁
      have hlen : F₂.blocks.length = F₁.blocks.length := by
        have := congrArg List.length hids; simpa using this
      have hs_i := congrArg (·[i]?) hsuccs
      simp only [List.getElem?_map, List.getElem?_eq_getElem (hlen.symm ▸ hi), List.getElem?_eq_getElem hi,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs_i
      exact ⟨F₂.blocks[i]'(hlen.symm ▸ hi), List.getElem_mem _, hs_i.1, hs_i.2⟩
    refine cfgOk_intro he₂ he₂phi hnd₂ ?_ ?_
    · intro b₂ hb₂ t ht
      obtain ⟨b₁, hb₁, hid, hts, -⟩ := hsucc_eq b₂ hb₂
      rw [hts] at ht
      obtain ⟨hne, bt, hbt, hbtid⟩ := (hblk₁ b₁ hb₁).1 t ht
      obtain ⟨bt₂, hbt₂, hbt₂id, -⟩ := hsucc_eq' bt hbt
      exact ⟨he_id ▸ hne, bt₂, hbt₂, hbt₂id.trans hbtid⟩
    · intro b₂ hb₂ phi hφ
      obtain ⟨b₁, hb₁, hid, -, hph⟩ := hsucc_eq b₂ hb₂
      have hmem : phi.incoming.map (·.2) ∈ b₁.phis.map (fun φ => φ.incoming.map (·.2)) := by
        rw [← hph]; exact List.mem_map_of_mem hφ
      obtain ⟨phi₁, hφ₁, heq⟩ := List.mem_map.mp hmem
      obtain ⟨hndp, hiff⟩ := (hblk₁ b₁ hb₁).2 phi₁ hφ₁
      rw [← heq]
      refine ⟨hndp, fun p => ?_⟩
      rw [hiff p]
      constructor
      · rintro ⟨bp₁, hbp₁, rfl, hbs⟩
        obtain ⟨bp₂, hbp₂, hbp₂id, hbp₂s⟩ := hsucc_eq' bp₁ hbp₁
        exact ⟨bp₂, hbp₂, hbp₂id, by rw [hbp₂s, hid]; exact hbs⟩
      · rintro ⟨bp₂, hbp₂, rfl, hbs⟩
        obtain ⟨bp₁, hbp₁, hbp₁id, hbp₁s, -⟩ := hsucc_eq bp₂ hbp₂
        exact ⟨bp₁, hbp₁, hbp₁id.symm, by rw [← hbp₁s, ← hid]; exact hbs⟩

/-- Unpack `rebuild` on a simple site (`s.shape ≠ .full`). -/
private theorem simple_extract {structs : List (String × List Ty)} {f g f' : HFunc}
    {s : InlineSite} (hns : s.shape ≠ .full) (hr : rebuild structs f g s = .ok f') :
    ∃ (b : HBlock) (pre : List HStmt) (rs : List (Nat × Ty)) (args : List Operand) (post : List HStmt)
      (n : String) (B b' : HBlock),
      g.blocks = [B] ∧ f.block? s.block = some b ∧
      b.body = pre ++ ⟨rs, .base (.call n args)⟩ :: post ∧
      g.params.length = args.length ∧ runsFresh (nextVal f) s.values = true ∧
      (∀ s₀ ∈ B.body, ∀ d ∈ s₀.dsts, (runMap s.values d.1).isSome = true) ∧
      (∀ os, B.term = .base (.ret os) →
        s.results.length = rs.length ∧ os.length = rs.length ∧ s.results = os.map (sigma g.params args s.values)) ∧
      ((∀ os, B.term ≠ .base (.ret os)) → s.results = []) ∧
      ((∃ os, B.term = .base (.ret os) ∧ B.body = [] ∧
        b' = ⟨b.id, b.phis, pre ++ post, b.term⟩ ∧ s.results.length = rs.length ∧
        os.length = rs.length ∧ s.results = os.map (sigma g.params args s.values)) ∨
      (∃ os, B.term = .base (.ret os) ∧
        b' = ⟨b.id, b.phis, pre ++ B.body.map (copyStmt (sigma g.params args s.values) (nu s.values)) ++ post, b.term⟩ ∧
        s.results.length = rs.length ∧ os.length = rs.length ∧
        s.results = os.map (sigma g.params args s.values)) ∨
      (B.term.succs = [] ∧ (∀ os, B.term ≠ .base (.ret os)) ∧ b.term.succs = [] ∧
        b' = ⟨b.id, b.phis, pre ++ B.body.map (copyStmt (sigma g.params args s.values) (nu s.values)),
          B.term.mapOps (sigma g.params args s.values)⟩ ∧ s.results = [])) ∧
      f' = { f with blocks := f.blocks.map fun X =>
        let X := if X.id == b.id then b' else X
        ⟨X.id, X.phis.map (mapPhi (subst rs s.results)), X.body.map (HStmt.mapOps (subst rs s.results)),
          X.term.mapOps (subst rs s.results)⟩ } := by
  unfold rebuild at hr
  have ⟨fF, hsimp, hF⟩ : ∃ fF, simple f g s = .ok f' ∧ full structs f g (fullOf f g s) = .ok fF := by
    cases hsh : s.shape with
    | full => exact absurd hsh hns
    | remove | splice | spliceTerm =>
      simp only [hsh] at hr
      obtain ⟨fT, hsT, hr⟩ := bind_ok hr
      obtain ⟨_, hside, hr⟩ := bind_ok hr
      cases hr
      obtain ⟨fF, hF⟩ := simpleSideOk_full hside
      exact ⟨fF, hsT, hF⟩
  unfold simple at hsimp
  obtain ⟨⟨b, pre, rs, args, post⟩, hcall, hsimp⟩ := bind_ok hsimp
  obtain ⟨n, -, hbl, hbody⟩ := callAt_ok hcall
  change f.block? s.block = some b at hbl
  change b.body = pre ++ ⟨rs, .base (.call n args)⟩ :: post at hbody
  cases hgb : g.blocks with
  | nil => rw [hgb] at hsimp; cases hsimp
  | cons B rest =>
    cases rest with
    | cons _ _ => rw [hgb] at hsimp; cases hsimp
    | nil =>
      rw [hgb] at hsimp
      simp only at hsimp
      let σ := sigma g.params args s.values
      let ν := nu s.values
      let body := B.body.map (copyStmt σ ν)
      let sub := subst rs s.results
      have hfull_def : fullOf f g s =
          (match B.term with
           | .base (.ret _) =>
             { s with shape := .full, blocks := [⟨B.id, nextBlock f, 1⟩],
                      cont := some (nextBlock f + 1), returns := [B.id] }
           | _ =>
             { s with shape := .full, blocks := [⟨B.id, nextBlock f, 1⟩],
                      cont := none, returns := [] }) := by
        simp only [fullOf_eq_nextBlock, hgb]; cases B.term with | base t => cases t <;> rfl | _ => rfl
      have hfull_fields : (fullOf f g s).block = s.block ∧ (fullOf f g s).index = s.index ∧
          (fullOf f g s).callee = s.callee ∧ (fullOf f g s).values = s.values ∧
          (fullOf f g s).results = s.results ∧ (fullOf f g s).blocks = [⟨B.id, nextBlock f, 1⟩] := by
        rw [hfull_def]; cases B.term with
        | base t => cases t <;> simp
        | _ => simp
      have hF_facts : g.params.length = args.length ∧ runsFresh (nextVal f) s.values = true ∧
          (∀ s₀ ∈ B.body, ∀ d ∈ s₀.dsts, (runMap s.values d.1).isSome = true) ∧
          (∀ os, B.term = .base (.ret os) →
            s.results.length = rs.length ∧ os.length = rs.length ∧ s.results = os.map σ) ∧
          ((∀ os, B.term ≠ .base (.ret os)) → s.results = []) := by
        unfold full at hF
        obtain ⟨cF, hcallF, hF⟩ := bind_ok hF
        have hcall_same : callAt f (fullOf f g s) = callAt f s := by
          unfold callAt; rw [hfull_fields.1, hfull_fields.2.1, hfull_fields.2.2.1]
        rw [hcall_same, hcall] at hcallF; cases hcallF
        simp only [hgb, List.head?_cons, hfull_fields.2.2.2.1, hfull_fields.2.2.2.2.1,
          hfull_fields.2.2.2.2.2, nextValFast_eq, nextBlockFast_eq, argOkF_eq] at hF
        by_cases hlen : (args.length == g.params.length) = true
        swap; · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
        simp only [hlen, ↓reduceIte] at hF
        cases hfind : (args.zip g.params).find? (fun x => !argOk structs f.decls x.1 x.2.2) with
        | some _ => rw [hfind] at hF; cases hF
        | none =>
        rw [hfind] at hF; simp only at hF
        by_cases hvf : runsFresh (nextVal f) s.values = true
        swap; · simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
        simp only [hvf, ↓reduceIte] at hF
        by_cases hbf : runsFresh (nextBlock f) [⟨B.id, nextBlock f, 1⟩] = true
        swap; · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
        simp only [hbf, ↓reduceIte] at hF
        by_cases hbd : runsSrcDisjoint [⟨B.id, nextBlock f, 1⟩] = true
        swap; · simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
        simp only [hbd, ↓reduceIte] at hF
        by_cases hcf : (decide (nextBlock f ≤ (fullOf f g s).cont.getD 4294967295) &&
            !inDst [⟨B.id, nextBlock f, 1⟩] ((fullOf f g s).cont.getD 4294967295)) = true
        swap; · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
        simp only [hcf, ↓reduceIte] at hF
        have hrmB : runMap [⟨B.id, nextBlock f, 1⟩] B.id = some (nextBlock f) := by simp [runMap]
        rw [hrmB] at hF; simp only at hF
        obtain ⟨copies, hcopies, hF⟩ := bind_ok hF
        have hcps := copies_ok hcopies
        have hpair : (B.id, nextBlock f) ∈ runPairs [⟨B.id, nextBlock f, 1⟩] := by simp [runPairs]
        obtain ⟨_, -, blk', hgb', hcokB, -⟩ := forall₂_left_mem hcps hpair
        have hgbB : g.block? B.id = some B := by simp [HFunc.block?, hgb]
        rw [hgbB] at hgb'; cases hgb'
        have hdstsB : ∀ s₀ ∈ B.body, ∀ d ∈ s₀.dsts, (runMap s.values d.1).isSome = true :=
          fun s₀ hs₀ d hd => defOk_mapped (((copyOk_spec hcokB).2.1 s₀ hs₀).1 d hd)
        refine ⟨by simpa using (beq_iff_eq.mp hlen).symm, hvf, hdstsB, fun os hos => ?_, fun hnr => ?_⟩
        · have hcont_ret : (fullOf f g s).cont = some (nextBlock f + 1) ∧ (fullOf f g s).returns = [B.id] := by
            rw [hfull_def, hos]; exact ⟨rfl, rfl⟩
          rw [hcont_ret.1, hcont_ret.2] at hF
          simp only at hF
          by_cases hrl : (s.results.length == rs.length) = true
          swap; · simp only [hrl, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
          simp only [hrl, ↓reduceIte] at hF
          obtain ⟨rets, hrets, hF⟩ := bind_ok hF
          have hrs := (mapE_ok hrets).imp fun R q hq => ret_ok hq
          cases rets with
          | nil => cases hrs
          | cons q rets' =>
          rcases q with ⟨R', os'⟩
          rcases hrs with _ | ⟨⟨hq1, ⟨blkR, hgbR, htermR, hosl⟩, -⟩, hnil⟩
          cases hnil
          rw [hgbB] at hgbR; cases hgbR
          rw [hos] at htermR
          have hos'_eq : os' = os := by cases htermR; rfl
          rw [hos'_eq] at hF hosl
          dsimp only at hosl
          simp only at hF
          split at hF
          · cases hF
          next hbad =>
          have hnone := List.findSome?_eq_none_iff.mp (Option.eq_none_iff_forall_ne_some.mpr hbad)
          have hrl' : s.results.length = rs.length := by simpa using hrl
          refine ⟨hrl', hosl, ?_⟩
          apply List.ext_getElem (by simp; omega)
          intro i h1 h2
          have hmem : ((os[i]'(by omega), rs[i]'(by omega)), s.results[i]) ∈ (os.zip rs).zip s.results := by
            have h1' : ((os.zip rs).zip s.results)[i]'(by simp; omega) =
                ((os.zip rs)[i]'(by simp; omega), s.results[i]) := List.getElem_zip
            have h2' : (os.zip rs)[i]'(by simp; omega) = (os[i]'(by omega), rs[i]'(by omega)) := List.getElem_zip
            rw [h2'] at h1'; rw [← h1']; exact List.getElem_mem _
          have hx := hnone _ hmem
          simp only at hx
          by_cases h1' : (!argOk structs g.decls (os[i]'(by omega)) (rs[i]'(by omega)).2) = true
          · simp only [h1', ↓reduceIte] at hx; cases hx
          · simp only [h1', Bool.false_eq_true, ↓reduceIte] at hx
            by_cases h2' : (s.results[i] != sigma g.params args s.values (os[i]'(by omega))) = true
            · simp only [h2', ↓reduceIte] at hx; cases hx
            · rw [List.getElem_map]
              simpa [σ] using h2'
        · have hcont_none : (fullOf f g s).cont = none ∧ (fullOf f g s).returns = [] := by
            rw [hfull_def]
            cases htm : B.term with
            | base t =>
              cases t with
              | ret os => exact absurd htm (hnr os)
              | _ => exact ⟨rfl, rfl⟩
            | _ => exact ⟨rfl, rfl⟩
          rw [hcont_none.1, hcont_none.2] at hF
          simp only at hF
          by_cases hrr : (([] : List Nat).isEmpty && s.results.isEmpty) = true
          swap; · simp only [hrr, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hrr
          exact hrr.2
      obtain ⟨harity, hvf, hdstsB, hret_spec, hnoret_spec⟩ := hF_facts
      have ⟨b', hb'_cases, hf'_eq⟩ : ∃ b' : HBlock,
          ((∃ os, B.term = .base (.ret os) ∧ B.body = [] ∧
            b' = ⟨b.id, b.phis, pre ++ post, b.term⟩ ∧ s.results.length = rs.length ∧
            os.length = rs.length ∧ s.results = os.map σ) ∨
          (∃ os, B.term = .base (.ret os) ∧
            b' = ⟨b.id, b.phis, pre ++ body ++ post, b.term⟩ ∧ s.results.length = rs.length ∧
            os.length = rs.length ∧ s.results = os.map σ) ∨
          (B.term.succs = [] ∧ (∀ os, B.term ≠ .base (.ret os)) ∧ b.term.succs = [] ∧
            b' = ⟨b.id, b.phis, pre ++ body, B.term.mapOps σ⟩ ∧ s.results = [])) ∧
          f' = { f with blocks := f.blocks.map fun X =>
            let X := if X.id == b.id then b' else X
            ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ } := by
        cases hsh : s.shape with
        | full => exact absurd hsh hns
        | remove =>
          rw [hsh] at hsimp
          cases htm : B.term with
          | base t =>
            cases t with
            | ret os =>
              rw [htm] at hsimp; simp only at hsimp
              by_cases hempty : B.body.isEmpty = true
              · simp only [hempty, ↓reduceIte] at hsimp
                obtain ⟨_, hb', hf'⟩ := bind_ok hsimp; cases hb'
                have hf'_eq : f' = { f with blocks := f.blocks.map fun X =>
                    let X := if X.id == b.id then ⟨b.id, b.phis, pre ++ post, b.term⟩ else X
                    ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ } := by
                  rw [← simple_blocks_eq]
                  by_cases hrs : rs.isEmpty = true <;> simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hf' ⊢ <;> cases hf' <;> rfl
                obtain ⟨h1, h2, h3⟩ := hret_spec os htm
                exact ⟨_, .inl ⟨os, rfl, List.isEmpty_iff.mp hempty, rfl, h1, h2, h3⟩, hf'_eq⟩
              · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hsimp; cases hsimp
            | _ => rw [htm] at hsimp; cases hsimp
          | _ => rw [htm] at hsimp; cases hsimp
        | splice =>
          rw [hsh] at hsimp
          cases htm : B.term with
          | base t =>
            cases t with
            | ret os =>
              rw [htm] at hsimp; simp only at hsimp
              obtain ⟨_, hb', hf'⟩ := bind_ok hsimp; cases hb'
              have hf'_eq : f' = { f with blocks := f.blocks.map fun X =>
                  let X := if X.id == b.id then ⟨b.id, b.phis, pre ++ body ++ post, b.term⟩ else X
                  ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ } := by
                rw [← simple_blocks_eq]
                by_cases hrs : rs.isEmpty = true <;> simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hf' ⊢ <;> cases hf' <;> rfl
              obtain ⟨h1, h2, h3⟩ := hret_spec os htm
              exact ⟨_, .inr (.inl ⟨os, rfl, rfl, h1, h2, h3⟩), hf'_eq⟩
            | _ => rw [htm] at hsimp; cases hsimp
          | _ => rw [htm] at hsimp; cases hsimp
        | spliceTerm =>
          rw [hsh] at hsimp
          dsimp only at hsimp
          have hst_go : B.term.succs = [] ∧ (∀ os, B.term ≠ .base (.ret os)) ∧ b.term.succs = [] ∧
              f' = { f with blocks := f.blocks.map fun X =>
                let X := if X.id == b.id then ⟨b.id, b.phis, pre ++ body, B.term.mapOps σ⟩ else X
                ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ } := by
            have hnr_term : B.term.succs.isEmpty = true ∧ (∀ os, B.term ≠ .base (.ret os)) ∧
                (if b.term.succs.isEmpty = true then
                  (pure ⟨b.id, b.phis, pre ++ body, B.term.mapOps σ⟩ : Except String HBlock) >>= fun b' =>
                    if rs.isEmpty then
                      pure { f with blocks := f.blocks.map fun X => if X.id == b.id then b' else X }
                    else
                      pure { f with blocks := f.blocks.map fun X =>
                        let X := if X.id == b.id then b' else X
                        ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ }
                else do
                  throw s!"block{b.id} has a successor"
                  let b' : HBlock ← pure ⟨b.id, b.phis, pre ++ body, B.term.mapOps σ⟩
                  if rs.isEmpty then
                    pure { f with blocks := f.blocks.map fun X => if X.id == b.id then b' else X }
                  else
                    pure { f with blocks := f.blocks.map fun X =>
                      let X := if X.id == b.id then b' else X
                      ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ }) = .ok f' := by
              cases htm : B.term with
              | base t =>
                cases t with
                | ret os => rw [htm] at hsimp; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hsimp; cases hsimp
                | _ =>
                  rw [htm] at hsimp; simp only [Bool.not_false, Bool.and_true] at hsimp
                  split at hsimp
                  · rename_i hs; exact ⟨hs, (fun _ h => by cases h), hsimp⟩
                  · cases hsimp
              | _ =>
                rw [htm] at hsimp; simp only [Bool.not_false, Bool.and_true] at hsimp
                split at hsimp
                · rename_i hs; exact ⟨hs, (fun _ h => by cases h), hsimp⟩
                · cases hsimp
            obtain ⟨hs1, hnr, hsimp2⟩ := hnr_term
            cases hs2 : b.term.succs.isEmpty with
            | false => rw [hs2] at hsimp2; simp only [Bool.false_eq_true, ↓reduceIte] at hsimp2; cases hsimp2
            | true =>
              rw [hs2] at hsimp2; simp only [↓reduceIte] at hsimp2
              obtain ⟨_, hb', hf'⟩ := bind_ok hsimp2; cases hb'
              have hf'_eq : f' = { f with blocks := f.blocks.map fun X =>
                  let X := if X.id == b.id then ⟨b.id, b.phis, pre ++ body, B.term.mapOps σ⟩ else X
                  ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ } := by
                rw [← simple_blocks_eq]
                by_cases hrs : rs.isEmpty = true <;> simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hf' ⊢ <;> cases hf' <;> rfl
              exact ⟨List.isEmpty_iff.mp hs1, hnr, List.isEmpty_iff.mp hs2, hf'_eq⟩
          exact ⟨_, .inr (.inr ⟨hst_go.1, hst_go.2.1, hst_go.2.2.1, rfl, hnoret_spec hst_go.2.1⟩), hst_go.2.2.2⟩
      exact ⟨b, pre, rs, args, post, n, B, b', rfl, hbl, hbody, harity, hvf, hdstsB,
        hret_spec, hnoret_spec, hb'_cases, hf'_eq⟩

/-- Distinctness of declared value IDs after a simple inline site. -/
private theorem simple_defList_nodup {f g : HFunc} {Tf Tg : Steps.DomTree} {s : InlineSite}
    {b B b' : HBlock} {pre post : List HStmt} {rs : List (Nat × Ty)} {args : List Operand} {n : String}
    (hpf : hPreWith f.skel Tf = true) (hpg : hPreWith g.skel Tg = true)
    (hgb : g.blocks = [B]) (hbm : b ∈ f.blocks)
    (hbody : b.body = pre ++ ⟨rs, .base (.call n args)⟩ :: post)
    (hvf : runsFresh (nextVal f) s.values = true)
    (hdstsB : ∀ s₀ ∈ B.body, ∀ d ∈ s₀.dsts, (runMap s.values d.1).isSome = true)
    (hb'_cases :
      b' = ⟨b.id, b.phis, pre ++ post, b.term⟩ ∨
      b' = ⟨b.id, b.phis, pre ++ B.body.map (copyStmt (sigma g.params args s.values) (nu s.values)) ++ post, b.term⟩ ∨
      b' = ⟨b.id, b.phis, pre ++ B.body.map (copyStmt (sigma g.params args s.values) (nu s.values)),
        B.term.mapOps (sigma g.params args s.values)⟩) :
    let sub := subst rs s.results
    let fT : HFunc := { f with blocks := f.blocks.map fun X =>
      let X := if X.id == b.id then b' else X
      ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ }
    ((Steps.defList fT.skel).map (·.1)).Nodup := by
  intro sub fT
  let σ := sigma g.params args s.values
  let ν := nu s.values
  let body := B.body.map (copyStmt σ ν)
  have hB_phis : B.phis = [] := by
    obtain ⟨eg, heg, hegphi, -, -⟩ := cfgOk_spec (hPreWith_cfgOk hpg)
    rw [skel_blocks, hgb] at heg; cases heg
    simpa [H.HBlock.skel] using hegphi
  rw [defList_map_fst]
  have hfnd := hPre_decls_nodup hpf
  have hgnd := hPre_decls_nodup hpg
  have hfids_lt : ∀ d ∈ f.decls, d.1 < nextVal f := fun d hd => by
    rw [decls_eq, List.mem_append] at hd
    rcases hd with hp | hb
    · exact lt_nextVal (HFunc.param_mem hp)
    · obtain ⟨X, hX, hXd⟩ := List.mem_flatMap.mp hb
      have hin := HFunc.blockIn hX
      rcases List.mem_append.mp hXd with hph | hst
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph; exact lt_nextVal (hin.phiDst φ hφ)
      · obtain ⟨s₀, hs₀, hdd⟩ := List.mem_flatMap.mp hst; exact lt_nextVal (hin.dsts s₀ hs₀ d hdd)
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hbm
  have hfn_ids : (f.blocks.map (·.id)).Nodup := by
    have := hPreWith_ids hpf; rw [skel_blocks, List.map_map] at this
    simpa [H.HBlock.skel, Function.comp_def] using this
  rw [hsplit, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hfn_ids
  have hmap_decls : ∀ X : HBlock,
      (blockDecls ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩).map (·.1) =
      (blockDecls X).map (·.1) := fun X => by
    simp only [blockDecls, List.map_append, List.map_map, List.map_flatMap, List.flatMap_map, Function.comp_def]
    congr 1
  have hfT_eq : fT.decls.map (·.1) =
      f.params.map (·.1) ++ l₁.flatMap (fun X => (blockDecls X).map (·.1)) ++
      (blockDecls b').map (·.1) ++ l₂.flatMap (fun X => (blockDecls X).map (·.1)) := by
    rw [decls_eq]; simp only [fT, hsplit, List.map_append, List.map_cons, List.flatMap_append,
      List.flatMap_cons, List.map_flatMap, List.flatMap_map, List.append_assoc]
    congr 1; congr 1
    · exact List.flatMap_congr fun X hX => by
        have hne : X.id ≠ b.id := fun he => hfn_ids.2.2 X.id (List.mem_map_of_mem hX) b.id (List.mem_cons_self ..) he
        simp [hne, hmap_decls]
    · simp only [beq_self_eq_true, ↓reduceIte, hmap_decls]
      congr 1
      exact List.flatMap_congr fun X hX => by
        have hne : X.id ≠ b.id := fun he => hfn_ids.2.1.1 (he ▸ List.mem_map_of_mem hX)
        simp [hne, hmap_decls]
  have hbody_props : (body.flatMap fun s₀ => s₀.dsts.map (·.1)).Nodup ∧
      ∀ x ∈ body.flatMap (fun s₀ => s₀.dsts.map (·.1)), nextVal f ≤ x := by
    have hB_nd : (B.body.flatMap fun s₀ => s₀.dsts.map (·.1)).Nodup := by
      rw [decls_eq, hgb] at hgnd
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, blockDecls, hB_phis,
        List.map_nil, List.nil_append, List.map_append, List.map_flatMap] at hgnd
      exact (List.nodup_append.mp hgnd).2.1
    have heq_b : body.flatMap (fun s₀ => s₀.dsts.map (·.1)) =
        (B.body.flatMap fun s₀ => s₀.dsts.map (·.1)).map ν := by
      simp only [body, List.flatMap_map, List.map_flatMap]
      exact List.flatMap_congr fun s₀ _ => by simp [copyStmt, List.map_map, Function.comp_def]
    rw [heq_b]
    have hmapped : ∀ x ∈ B.body.flatMap (fun s₀ => s₀.dsts.map (·.1)), (runMap s.values x).isSome = true := by
      intro x hx
      obtain ⟨s₀, hs₀, hdx⟩ := List.mem_flatMap.mp hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hdx
      exact hdstsB s₀ hs₀ d hd
    refine ⟨List.Nodup.map_on (fun a ha b' hb' he => nu_inj hvf (hmapped a ha) (hmapped b' hb') he) hB_nd,
      fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact nu_lo hvf (hmapped y hy)
  rw [hfT_eq]
  rw [decls_eq, hsplit] at hfnd
  simp only [List.flatMap_append, List.flatMap_cons, blockDecls, hbody, List.map_append,
    List.map_flatMap, List.map_map, Function.comp_def, List.append_assoc] at hfnd
  rcases hb'_cases with rfl | rfl | rfl
  · simp only [blockDecls, List.map_append, List.map_map, List.map_flatMap, List.flatMap_append,
      Function.comp_def, List.append_assoc]
    refine hfnd.sublist (List.Sublist.append_left (List.Sublist.append_left (List.Sublist.append_left
      (List.Sublist.append_left ?_ _) _) _) _)
    exact List.sublist_append_right _ _
  · simp only [blockDecls, List.map_append, List.map_map, List.map_flatMap, List.flatMap_append,
      Function.comp_def, List.append_assoc]
    have hcaller_nd : (f.params.map (·.1) ++ (l₁.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))) ++
        (b.phis.map (·.dst) ++ (pre.flatMap (fun s => s.dsts.map (·.1)) ++
          (post.flatMap (fun s => s.dsts.map (·.1)) ++
            l₂.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1)))))))).Nodup :=
      hfnd.sublist (List.Sublist.append_left (List.Sublist.append_left (List.Sublist.append_left
        (List.Sublist.append_left (List.sublist_append_right _ _) _) _) _) _)
    have hcaller_lt : ∀ x ∈ f.params.map (·.1) ++ (l₁.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))) ++
        (b.phis.map (·.dst) ++ (pre.flatMap (fun s => s.dsts.map (·.1)) ++
          (post.flatMap (fun s => s.dsts.map (·.1)) ++
            l₂.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))))))), x < nextVal f := by
      intro x hx
      have hm : x ∈ f.decls.map (·.1) := by
        rw [decls_eq, hsplit]
        simp only [List.flatMap_append, List.flatMap_cons, blockDecls, hbody, List.map_append,
          List.map_flatMap, List.map_map, Function.comp_def, List.mem_append] at hx ⊢
        rcases hx with h | h | h | h | h | h <;> simp [h]
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm; exact hfids_lt d hd
    have hperm : (f.params.map (·.1) ++ (l₁.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))) ++
        (b.phis.map (·.dst) ++ (pre.flatMap (fun s => s.dsts.map (·.1)) ++
          (body.flatMap (fun s => s.dsts.map (·.1)) ++ (post.flatMap (fun s => s.dsts.map (·.1)) ++
            l₂.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))))))))).Perm
        ((f.params.map (·.1) ++ (l₁.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))) ++
          (b.phis.map (·.dst) ++ (pre.flatMap (fun s => s.dsts.map (·.1)) ++
            (post.flatMap (fun s => s.dsts.map (·.1)) ++
              l₂.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1)))))))) ++
          body.flatMap (fun s => s.dsts.map (·.1))) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ ?_)))
      exact List.perm_append_comm.trans (by simp [List.append_assoc])
    rw [hperm.nodup_iff, List.nodup_append]
    exact ⟨hcaller_nd, hbody_props.1, fun a ha b' hb' hab => by
      subst hab; have := hcaller_lt a ha; have := hbody_props.2 a hb'; omega⟩
  · simp only [blockDecls, List.map_append, List.map_map, List.map_flatMap, List.flatMap_append,
      Function.comp_def, List.append_assoc]
    have hcaller_nd : (f.params.map (·.1) ++ (l₁.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))) ++
        (b.phis.map (·.dst) ++ (pre.flatMap (fun s => s.dsts.map (·.1)) ++
          l₂.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))))))).Nodup :=
      hfnd.sublist (List.Sublist.append_left (List.Sublist.append_left (List.Sublist.append_left
        (List.Sublist.append_left ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)) _) _) _) _)
    have hcaller_lt : ∀ x ∈ f.params.map (·.1) ++ (l₁.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))) ++
        (b.phis.map (·.dst) ++ (pre.flatMap (fun s => s.dsts.map (·.1)) ++
          l₂.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1)))))), x < nextVal f := by
      intro x hx
      have hm : x ∈ f.decls.map (·.1) := by
        rw [decls_eq, hsplit]
        simp only [List.flatMap_append, List.flatMap_cons, blockDecls, hbody, List.map_append,
          List.map_flatMap, List.map_map, Function.comp_def, List.mem_append] at hx ⊢
        rcases hx with h | h | h | h | h <;> simp [h]
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm; exact hfids_lt d hd
    have hperm : (f.params.map (·.1) ++ (l₁.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))) ++
        (b.phis.map (·.dst) ++ (pre.flatMap (fun s => s.dsts.map (·.1)) ++
          (body.flatMap (fun s => s.dsts.map (·.1)) ++
            l₂.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1)))))))).Perm
        ((f.params.map (·.1) ++ (l₁.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))) ++
          (b.phis.map (·.dst) ++ (pre.flatMap (fun s => s.dsts.map (·.1)) ++
            l₂.flatMap (fun x => x.phis.map (·.dst) ++ x.body.flatMap (fun s => s.dsts.map (·.1))))))) ++
          body.flatMap (fun s => s.dsts.map (·.1))) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ ?_)))
      exact List.perm_append_comm
    rw [hperm.nodup_iff, List.nodup_append]
    exact ⟨hcaller_nd, hbody_props.1, fun a ha b' hb' hab => by
      subst hab; have := hcaller_lt a ha; have := hbody_props.2 a hb'; omega⟩

/-- Bundled context for SSA preservation across a simple inline site. -/
private structure SimpleCtx where
  f : HFunc
  g : HFunc
  Tf : Steps.DomTree
  Tg : Steps.DomTree
  s : InlineSite
  b : HBlock
  pre : List HStmt
  rs : List (Nat × Ty)
  args : List Operand
  post : List HStmt
  n : String
  B : HBlock
  b' : HBlock
  e₀ : HBlock
  hpf : hPreWith f.skel Tf = true
  hpg : hPreWith g.skel Tg = true
  hgb : g.blocks = [B]
  hbm : b ∈ f.blocks
  hbody : b.body = pre ++ ⟨rs, .base (.call n args)⟩ :: post
  harity : g.params.length = args.length
  hvf_runs : runsFresh (nextVal f) s.values = true
  hdstsB : ∀ s₀ ∈ B.body, ∀ d ∈ s₀.dsts, (runMap s.values d.1).isSome = true
  hret_spec : ∀ os, B.term = .base (.ret os) →
    s.results.length = rs.length ∧ os.length = rs.length ∧ s.results = os.map (sigma g.params args s.values)
  hnoret_spec : (∀ os, B.term ≠ .base (.ret os)) → s.results = []
  hb'_cases :
    (∃ os, B.term = .base (.ret os) ∧ B.body = [] ∧
      b' = ⟨b.id, b.phis, pre ++ post, b.term⟩ ∧ s.results.length = rs.length ∧
      os.length = rs.length ∧ s.results = os.map (sigma g.params args s.values)) ∨
    (∃ os, B.term = .base (.ret os) ∧
      b' = ⟨b.id, b.phis, pre ++ B.body.map (copyStmt (sigma g.params args s.values) (nu s.values)) ++ post, b.term⟩ ∧
      s.results.length = rs.length ∧ os.length = rs.length ∧
      s.results = os.map (sigma g.params args s.values)) ∨
    (B.term.succs = [] ∧ (∀ os, B.term ≠ .base (.ret os)) ∧ b.term.succs = [] ∧
      b' = ⟨b.id, b.phis, pre ++ B.body.map (copyStmt (sigma g.params args s.values) (nu s.values)),
        B.term.mapOps (sigma g.params args s.values)⟩ ∧ s.results = [])
  he₀ : f.blocks.head? = some e₀

namespace SimpleCtx

def σ (C : SimpleCtx) : Operand → Operand := sigma C.g.params C.args C.s.values
def ν (C : SimpleCtx) : Nat → Nat := nu C.s.values
def body (C : SimpleCtx) : List HStmt := C.B.body.map (copyStmt C.σ C.ν)
def sub (C : SimpleCtx) : Operand → Operand := subst C.rs C.s.results

def fT (C : SimpleCtx) : HFunc :=
  { C.f with blocks := C.f.blocks.map fun X =>
    let X := if X.id == C.b.id then C.b' else X
    ⟨X.id, X.phis.map (mapPhi C.sub), X.body.map (HStmt.mapOps C.sub), X.term.mapOps C.sub⟩ }

def inR (C : SimpleCtx) (x : Nat) : Prop := ∃ bs, Steps.Path C.f.skel C.e₀.id x bs
def pe (C : SimpleCtx) : Nat := (C.Tf.post.find? C.e₀.id).getD 0
noncomputable def T' (C : SimpleCtx) : Steps.DomTree :=
  mkDomTree C.f.skel C.inR (fun x => C.Tf.idom.find? x) (fun x => (C.Tf.post.find? x).getD 0) C.pe
def DT (C : SimpleCtx) : Steps.NatMap Steps.Def := Steps.defsOf C.fT.skel

theorem b'_id (C : SimpleCtx) : C.b'.id = C.b.id := by
  rcases C.hb'_cases with ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ <;> simp [h]

theorem b'_phis (C : SimpleCtx) : C.b'.phis = C.b.phis := by
  rcases C.hb'_cases with ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ <;> simp [h]

theorem b'_succs (C : SimpleCtx) : C.b'.term.succs = C.b.term.succs := by
  rcases C.hb'_cases with ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨h1, _, h2, h, -⟩
  · simp [h]
  · simp [h]
  · simp [h, mapOps_succs, h1, h2]

theorem B_phis (C : SimpleCtx) : C.B.phis = [] := by
  obtain ⟨eg, heg, hegphi, -, -⟩ := cfgOk_spec (hPreWith_cfgOk C.hpg)
  rw [skel_blocks, C.hgb] at heg; cases heg
  simpa [H.HBlock.skel] using hegphi

theorem hvf (C : SimpleCtx) : C.Tf.valid C.f.skel = true := hPreWith_valid C.hpf
theorem hfnd (C : SimpleCtx) : (C.f.skel.blocks.map (·.id)).Nodup := hPreWith_ids C.hpf
theorem hesk (C : SimpleCtx) : C.f.skel.blocks.head? = some C.e₀.skel := skel_head C.f C.he₀
theorem hvg (C : SimpleCtx) : C.Tg.valid C.g.skel = true := hPreWith_valid C.hpg
theorem hgnd (C : SimpleCtx) : (C.g.skel.blocks.map (·.id)).Nodup := hPreWith_ids C.hpg
theorem hgesk (C : SimpleCtx) : C.g.skel.blocks.head? = some C.B.skel := by simp [skel_blocks, C.hgb]

theorem hrest (C : SimpleCtx) :
    C.T'.valid C.f.skel = true ∧
    ∀ {u v}, C.Tf.Anc u v → C.inR v → C.T'.Anc u v ∧ C.T'.ancE u v = true :=
  restrict_hPreWith C.hpf C.he₀

theorem hdef_nd (C : SimpleCtx) : ((Steps.defList C.fT.skel).map (·.1)).Nodup :=
  simple_defList_nodup C.hpf C.hpg C.hgb C.hbm C.hbody C.hvf_runs C.hdstsB (by
    rcases C.hb'_cases with ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h))

theorem hDT_param (C : SimpleCtx) {p} (hp : p ∈ C.f.params) : C.DT.find? p.1 = some .param :=
  defsOf_param C.hdef_nd hp

theorem hmem_fT (C : SimpleCtx) {X} (hX : X ∈ C.f.blocks) :
    let X' := if X.id == C.b.id then C.b' else X
    (⟨X'.id, X'.phis.map (mapPhi C.sub), X'.body.map (HStmt.mapOps C.sub), X'.term.mapOps C.sub⟩ : HBlock).skel ∈ C.fT.skel.blocks :=
  List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨X, hX, rfl⟩, rfl⟩

theorem hDT_other (C : SimpleCtx) {X} (hX : X ∈ C.f.blocks) (hne : X.id ≠ C.b.id) :
    (∀ φ ∈ X.phis, C.DT.find? φ.dst = some (.phi X.id)) ∧
    (∀ j s₀, X.body[j]? = some s₀ → ∀ d ∈ s₀.dsts, C.DT.find? d.1 = some (.stmt X.id j)) := by
  have hmem := C.hmem_fT hX
  simp only [show (X.id == C.b.id) = false by simpa using hne, Bool.false_eq_true, ↓reduceIte] at hmem
  refine ⟨fun φ hφ => ?_, fun j s₀ hs₀ d hd => ?_⟩
  · have h1 := defsOf_phi C.hdef_nd hmem (show mapPhi C.sub φ ∈ _ from List.mem_map_of_mem hφ)
    simpa [DT, H.HBlock.skel, mapPhi] using h1
  · have hget : (⟨X.id, X.phis.map (mapPhi C.sub), X.body.map (HStmt.mapOps C.sub), X.term.mapOps C.sub⟩ : HBlock).skel.body[j]? =
        some ⟨s₀.dsts, (s₀.inst.mapOps C.sub).skel⟩ := by
      simp only [H.HBlock.skel, List.getElem?_map, hs₀, Option.map_some, HStmt.mapOps]
    exact defsOf_stmt C.hdef_nd hmem hget hd

theorem hDT_b_phi (C : SimpleCtx) {φ} (hφ : φ ∈ C.b.phis) : C.DT.find? φ.dst = some (.phi C.b.id) := by
  have hmem := C.hmem_fT C.hbm
  simp only [beq_self_eq_true, ↓reduceIte] at hmem
  have h1 := defsOf_phi C.hdef_nd hmem (show mapPhi C.sub φ ∈ _ from List.mem_map.mpr ⟨φ, C.b'_phis ▸ hφ, rfl⟩)
  simpa [DT, H.HBlock.skel, C.b'_id, mapPhi] using h1

theorem hDT_b_stmt (C : SimpleCtx) {j s₀} (hs₀ : C.b'.body[j]? = some s₀) {d} (hd : d ∈ s₀.dsts) :
    C.DT.find? d.1 = some (.stmt C.b.id j) := by
  have hmem := C.hmem_fT C.hbm
  simp only [beq_self_eq_true, ↓reduceIte] at hmem
  have hget : (⟨C.b'.id, C.b'.phis.map (mapPhi C.sub), C.b'.body.map (HStmt.mapOps C.sub), C.b'.term.mapOps C.sub⟩ : HBlock).skel.body[j]? =
      some ⟨s₀.dsts, (s₀.inst.mapOps C.sub).skel⟩ := by
    simp only [H.HBlock.skel, List.getElem?_map, hs₀, Option.map_some, HStmt.mapOps]
  have h1 := defsOf_stmt C.hdef_nd hmem hget hd
  simpa [DT, H.HBlock.skel, C.b'_id] using h1

theorem hDT_caller_ne_b (C : SimpleCtx) {v d} (hdef : Steps.DefinedIn C.f.skel d v) (hne : d ≠ C.b.id) :
    C.DT.find? v = some (.phi d) ∨ ∃ j, C.DT.find? v = some (.stmt d j) := by
  obtain ⟨blk, hblk, hdef⟩ := hdef
  rw [skel_block?] at hblk
  obtain ⟨X, hX, rfl⟩ := Option.map_eq_some_iff.mp hblk
  have hXm := List.mem_of_find?_eq_some hX
  have hXid : X.id = d := by simpa using List.find?_some hX
  subst hXid
  rcases hdef with hph | ⟨s₀, hs₀, hd⟩
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
    exact .inl ((C.hDT_other hXm hne).1 φ hφ)
  · simp only [H.HBlock.skel, List.mem_map] at hs₀
    obtain ⟨s₁, hs₁, rfl⟩ := hs₀
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs₁
    obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hd
    exact .inr ⟨j, (C.hDT_other hXm hne).2 j _ (List.getElem?_eq_getElem hj) dd hdd⟩

theorem hsub_sigma (C : SimpleCtx) (hrb : (C.Tf.reach.find? C.b.id).isSome = true) (o : Operand)
    (ho : (∃ n w, o = .imm n w) ∨ (∃ x, o = .var x ∧ x ∈ C.g.params.map (·.1)) ∨
          (∃ x, o = .var x ∧ x ∉ C.g.params.map (·.1) ∧ (runMap C.s.values x).isSome = true)) :
    C.sub (C.σ o) = C.σ o := by
  rcases ho with ⟨n, w, rfl⟩ | ⟨x, rfl, hxp⟩ | ⟨x, rfl, hxnp, hxm⟩
  · rfl
  · rcases sigma_cases' (vals := C.s.values) C.harity (.var x) with ⟨_, _, h, _⟩ | ⟨_, h, _, harg⟩ | ⟨_, h, hnp, _⟩
    · cases h
    · cases h
      cases ha : C.σ (.var x) with
      | imm => rfl
      | var y =>
        have hnr := args_not_results C.hpf C.hbm C.hbody hrb (.var y) (ha ▸ harg) y (by simp [Operand.ids])
        exact subst_var_other hnr
    · cases h; exact absurd hxp hnp
  · rcases sigma_cases' (vals := C.s.values) C.harity (.var x) with ⟨_, _, h, _⟩ | ⟨_, h, hxp, _⟩ | ⟨_, h, _, hsig⟩
    · cases h
    · cases h; exact absurd hxp hxnp
    · cases h
      change C.sub (sigma C.g.params C.args C.s.values (.var x)) = sigma C.g.params C.args C.s.values (.var x)
      rw [hsig]
      have hge := nu_lo C.hvf_runs hxm
      have hnr : nu C.s.values x ∉ C.rs.map (·.1) := by
        intro hrm
        obtain ⟨d, hd, heq⟩ := List.mem_map.mp hrm
        have hin := HFunc.blockIn C.hbm
        have hcm : (⟨C.rs, .base (.call C.n C.args)⟩ : HStmt) ∈ C.b.body := by rw [C.hbody]; simp
        have hlt := lt_nextVal (hin.dsts _ hcm d hd)
        omega
      exact subst_var_other hnr

theorem hsigma_use (C : SimpleCtx) (hrb : C.inR C.b.id) (k_g : Nat) (o : Operand)
    (hu_g : Steps.useOkE (Steps.defsOf C.g.skel) C.Tg C.B.id k_g o = true) :
    (match C.σ o with
      | .imm _ _ => True
      | .var y =>
        C.DT.find? y = some .param ∨
        C.DT.find? y = some (.phi C.b.id) ∨
        (∃ j < C.pre.length, C.DT.find? y = some (.stmt C.b.id j)) ∨
        (∃ d, d ≠ C.b.id ∧ C.Tf.Anc d C.b.id ∧
          (C.DT.find? y = some (.phi d) ∨ ∃ j, C.DT.find? y = some (.stmt d j)))) ∨
    (∃ j' < k_g, ∃ s₀, C.B.body[j']? = some s₀ ∧ ∃ d ∈ s₀.dsts, C.σ o = .var (C.ν d.1)) := by
  have hrb_f : (C.Tf.reach.find? C.b.id).isSome = true := path_reach C.hvf C.hesk hrb.choose_spec
  rcases sigma_cases' (vals := C.s.values) C.harity o with ⟨n, w, rfl, hsig⟩ | ⟨x, rfl, hxp, harg⟩ | ⟨x, rfl, hxnp, hsig⟩
  · left; change match sigma C.g.params C.args C.s.values (.imm n w) with | _ => _; rw [hsig]; trivial
  · left
    cases ha : C.σ (.var x) with
    | imm => trivial
    | var y =>
      have hya : .var y ∈ C.args := ha ▸ harg
      have hcs : C.b.body[C.pre.length]? = some ⟨C.rs, .base (.call C.n C.args)⟩ := by rw [C.hbody]; simp
      have hdomy : Steps.DomAt C.f.skel C.Tf C.b.id C.pre.length y :=
        MemLeg.ops_domAtW C.hpf (block_of_mem C.hpf C.hbm) hrb_f hcs (.var y)
          (by simp [HInst.args, HInst.skel, Inst.args, hya]) y rfl
      rcases hdomy with hyp | ⟨blkf, hblkf, hph | ⟨j, hj, sf, hsf, hdy⟩⟩ | ⟨df, hne, hancdf, hdef⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hyp
        exact .inl (C.hDT_param hp)
      · rw [skel_block?, block_of_mem C.hpf C.hbm] at hblkf; cases hblkf
        obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
        exact .inr (.inl (C.hDT_b_phi hφ))
      · rw [skel_block?, block_of_mem C.hpf C.hbm] at hblkf; cases hblkf
        simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hsf
        obtain ⟨s₀, hs₀, rfl⟩ := hsf
        have hs₀' : C.pre[j]? = some s₀ := by
          rw [C.hbody, List.getElem?_append_left (by omega)] at hs₀; exact hs₀
        obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hdy
        have hbp : C.b'.body[j]? = some s₀ := by
          rcases C.hb'_cases with ⟨_, _, _, hb'eq, -⟩ | ⟨_, _, hb'eq, -⟩ | ⟨_, _, _, hb'eq, -⟩
          · rw [hb'eq]; dsimp only; rw [List.getElem?_append_left hj]; exact hs₀'
          · rw [hb'eq]; dsimp only; rw [List.append_assoc, List.getElem?_append_left hj]; exact hs₀'
          · rw [hb'eq]; dsimp only; rw [List.getElem?_append_left hj]; exact hs₀'
        exact .inr (.inr (.inl ⟨j, hj, C.hDT_b_stmt hbp hdd⟩))
      · exact .inr (.inr (.inr ⟨df, hne, hancdf, C.hDT_caller_ne_b hdef hne⟩))
  · right
    have hdomx := Steps.useOkE_sound C.hgnd C.hvg hu_g
    have hgbB : C.g.block? C.B.id = some C.B := by simp [HFunc.block?, C.hgb]
    rcases hdomx with hxp | ⟨blkg, hblkg, hph | ⟨j', hj', sg, hsg, hdx⟩⟩ | ⟨dg, hne, -, blkg, hblkg, -⟩
    · exact absurd hxp hxnp
    · rw [skel_block?, hgbB] at hblkg; cases hblkg
      simp [H.HBlock.skel, C.B_phis] at hph
    · rw [skel_block?, hgbB] at hblkg; cases hblkg
      simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hsg
      obtain ⟨s₀, hs₀, rfl⟩ := hsg
      obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hdx
      exact ⟨j', hj', s₀, hs₀, dd, hdd, hsig⟩
    · rw [skel_block?] at hblkg
      obtain ⟨Bg, hBg, -⟩ := Option.map_eq_some_iff.mp hblkg
      have hBgm := List.mem_of_find?_eq_some hBg
      rw [C.hgb, List.mem_singleton] at hBgm
      have hBgi : Bg.id = dg := by simpa using List.find?_some hBg
      rw [hBgm] at hBgi
      exact absurd hBgi.symm hne

theorem hDT_body_stmt (C : SimpleCtx) {j' s₀ d} (hs₀ : C.B.body[j']? = some s₀) (hd : d ∈ s₀.dsts)
    (hnotempty : ∀ os, C.B.term = .base (.ret os) → C.B.body = [] → False) :
    C.DT.find? (C.ν d.1) = some (.stmt C.b.id (C.pre.length + j')) := by
  have hbp : C.b'.body[C.pre.length + j']? = some (copyStmt C.σ C.ν s₀) := by
    rcases C.hb'_cases with ⟨os, hos, hempty, -, -⟩ | ⟨_, _, hb'eq, -⟩ | ⟨_, _, _, hb'eq, -⟩
    · exact absurd hempty (hnotempty os hos)
    · rw [hb'eq]; dsimp only
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by simp; exact (List.getElem?_eq_some_iff.mp hs₀).1)]
      simp only [List.getElem?_map, hs₀, Option.map_some]; rfl
    · rw [hb'eq]; dsimp only
      rw [List.getElem?_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left, List.getElem?_map, hs₀, Option.map_some]; rfl
  exact C.hDT_b_stmt hbp (List.mem_map.mpr ⟨d, hd, rfl⟩)

theorem hres_simple (C : SimpleCtx) (hrb : C.inR C.b.id) {r} (hr : r ∈ C.rs.map (·.1)) :
    (∀ os, C.B.term = .base (.ret os) → C.B.body = [] →
      C.b' = ⟨C.b.id, C.b.phis, C.pre ++ C.post, C.b.term⟩ →
      match C.sub (.var r) with
      | .imm _ _ => True
      | .var y => C.DT.find? y = some .param ∨ C.DT.find? y = some (.phi C.b.id) ∨
          (∃ j < C.pre.length, C.DT.find? y = some (.stmt C.b.id j)) ∨
          (∃ d, d ≠ C.b.id ∧ C.Tf.Anc d C.b.id ∧
            (C.DT.find? y = some (.phi d) ∨ ∃ j, C.DT.find? y = some (.stmt d j)))) ∧
    (∀ os, C.B.term = .base (.ret os) →
      C.b' = ⟨C.b.id, C.b.phis, C.pre ++ C.body ++ C.post, C.b.term⟩ →
      match C.sub (.var r) with
      | .imm _ _ => True
      | .var y => C.DT.find? y = some .param ∨ C.DT.find? y = some (.phi C.b.id) ∨
          (∃ j < C.pre.length + C.body.length, C.DT.find? y = some (.stmt C.b.id j)) ∨
          (∃ d, d ≠ C.b.id ∧ C.Tf.Anc d C.b.id ∧
            (C.DT.find? y = some (.phi d) ∨ ∃ j, C.DT.find? y = some (.stmt d j)))) := by
  obtain ⟨hnd_rs, -⟩ := call_unique C.hpf C.hbm C.hbody
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  have hBr : (C.Tg.reach.find? C.B.id).isSome = true := (Steps.DomTree.valid_entry_core C.hvg C.hgesk).1
  obtain ⟨-, -, htmB⟩ := Steps.ssa_block (hPreWith_ssa C.hpg)
    (List.mem_map_of_mem (by rw [C.hgb]; exact List.mem_cons_self ..)) hBr
  constructor
  · intro os hos hempty hb'eq
    obtain ⟨hrl, hosl, hres⟩ := C.hret_spec os hos
    have hres_i : C.s.results[i]'(by omega) = C.σ (os[i]'(by omega)) := by
      have hq := congrArg (·[i]?) hres
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_map,
        List.getElem?_eq_getElem (by omega)] at hq
      exact Option.some.inj hq
    have hsub_eq : C.sub (.var (C.rs[i]).1) = C.σ (os[i]'(by omega)) := by
      unfold sub; rw [subst_var_res hnd_rs hrl.symm hi]; exact hres_i
    rw [hsub_eq]
    have hu_g : Steps.useOkE (Steps.defsOf C.g.skel) C.Tg C.B.id C.B.body.length (os[i]'(by omega)) = true := by
      have := htmB (os[i]'(by omega)) (by simp [hos, HTerm.skel, Term.args, List.getElem_mem])
      simpa [H.HBlock.skel] using this
    rcases C.hsigma_use hrb C.B.body.length (os[i]'(by omega)) hu_g with hA | ⟨j', hj', -⟩
    · exact hA
    · rw [hempty] at hj'; cases hj'
  · intro os hos hb'eq
    obtain ⟨hrl, hosl, hres⟩ := C.hret_spec os hos
    have hres_i : C.s.results[i]'(by omega) = C.σ (os[i]'(by omega)) := by
      have hq := congrArg (·[i]?) hres
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_map,
        List.getElem?_eq_getElem (by omega)] at hq
      exact Option.some.inj hq
    have hsub_eq : C.sub (.var (C.rs[i]).1) = C.σ (os[i]'(by omega)) := by
      unfold sub; rw [subst_var_res hnd_rs hrl.symm hi]; exact hres_i
    rw [hsub_eq]
    have hu_g : Steps.useOkE (Steps.defsOf C.g.skel) C.Tg C.B.id C.B.body.length (os[i]'(by omega)) = true := by
      have := htmB (os[i]'(by omega)) (by simp [hos, HTerm.skel, Term.args, List.getElem_mem])
      simpa [H.HBlock.skel] using this
    rcases C.hsigma_use hrb C.B.body.length (os[i]'(by omega)) hu_g with hA | ⟨j', hj', s₀, hs₀, dd, hdd, hsig⟩
    · cases hso : C.σ (os[i]'(by omega)) with
      | imm => trivial
      | var y =>
        rw [hso] at hA
        rcases hA with h | h | ⟨j, hj, h⟩ | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl ⟨j, by omega, h⟩))
        · exact .inr (.inr (.inr h))
    · rw [hsig]
      have hDT_y : C.DT.find? (C.ν dd.1) = some (.stmt C.b.id (C.pre.length + j')) := by
        have hbp : C.b'.body[C.pre.length + j']? = some (copyStmt C.σ C.ν s₀) := by
          rw [hb'eq]; dsimp only
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left]
          rw [List.getElem?_append_left (by simp [body]; omega)]
          simp only [body, List.getElem?_map, hs₀, Option.map_some]
        exact C.hDT_b_stmt hbp (List.mem_map.mpr ⟨dd, hdd, rfl⟩)
      exact .inr (.inr (.inl ⟨C.pre.length + j', by simp [body]; omega, hDT_y⟩))

theorem hnot_anc_b_st (C : SimpleCtx) (hno : C.b.term.succs = []) {x} (hx : C.inR x) (hne : x ≠ C.b.id) :
    ¬ C.Tf.Anc C.b.id x := by
  intro ha
  obtain ⟨bs, hp⟩ := hx
  have hmem := Steps.DomTree.dominates C.hvf C.hesk hp ha
  have go : ∀ {y : Nat} {ys : List Nat}, Steps.Path C.f.skel C.e₀.id y ys → C.b.id ∈ ys → y = C.b.id := by
    intro y ys hp'
    induction hp' with
    | start => intro hm; simp only [List.mem_singleton] at hm; exact hm.symm
    | @edge p q ys hpath hedge ih =>
      intro hm
      rcases List.mem_cons.mp hm with rfl | htl
      · rfl
      · have hp_eq : p = C.b.id := ih htl
        subst hp_eq
        obtain ⟨blk, hblk, hsucc⟩ := hedge
        rw [skel_block?, block_of_mem C.hpf C.hbm] at hblk; cases hblk
        simp [H.HBlock.skel, skel_succs, hno] at hsucc
  exact hne (go hp hmem)

theorem anc_post_le (C : SimpleCtx) {u v} (ha : C.Tf.Anc u v) (hv : C.inR v) :
    (C.Tf.post.find? v).getD 0 ≤ (C.Tf.post.find? u).getD 0 := by
  induction ha with
  | refl => exact Nat.le_refl _
  | @step b₁ p₁ hp' _ ih =>
    obtain ⟨pe₀, -, hstf⟩ := valid_step_facts C.hvf C.hesk
    obtain ⟨bs₁, hp₁⟩ := hv
    have hrt₁ := path_reach C.hvf C.hesk hp₁
    have hmem₁ : ∃ bk ∈ C.f.skel.blocks, bk.id = b₁ := by
      cases hp₁ with
      | start => exact ⟨C.e₀.skel, List.mem_of_mem_head? C.hesk, rfl⟩
      | edge _ hedge =>
        obtain ⟨bk, hbk, hs⟩ := hedge
        obtain ⟨_, _, _, _, hfblk⟩ := cfgOk_spec (hPreWith_cfgOk C.hpf)
        exact ((hfblk bk (List.mem_of_find?_eq_some hbk)).1 b₁ hs).2
    obtain ⟨bk, hbk, hbkid⟩ := hmem₁
    have hne_e : bk.id ≠ C.e₀.skel.id := by
      intro he'; rw [hbkid] at he'; rw [he', (Steps.DomTree.valid_entry_core C.hvf C.hesk).2] at hp'; cases hp'
    obtain ⟨d', kb', kd', hid', hkb', hkd', -, -, hlt', -⟩ := hstf bk hbk (hbkid.symm ▸ hrt₁) hne_e
    rw [hbkid] at hid' hkb'; rw [hp'] at hid'; cases hid'
    obtain ⟨bs₂, hp₂, -⟩ := path_prefix hp₁ (Steps.DomTree.dominates C.hvf C.hesk hp₁ (.step hp' .refl))
    have := ih ⟨bs₂, hp₂⟩
    simp only [hkb', hkd', Option.getD_some] at this ⊢; omega

theorem anc_ne_of_strict (C : SimpleCtx) {d} {X : HBlock} (hX : X ∈ C.f.blocks) (hXb : X.id ≠ C.b.id)
    (hx : C.inR X.id) (hb : C.inR C.b.id) (had : C.Tf.Anc d C.b.id) (habx : C.Tf.Anc C.b.id X.id) :
    d ≠ X.id := by
  intro he; subst he
  have hle1 := C.anc_post_le had hb
  have hlt2 : (C.Tf.post.find? X.id).getD 0 < (C.Tf.post.find? C.b.id).getD 0 := by
    generalize hXid : X.id = xid at habx hXb hx ⊢
    cases habx with
    | refl => exact absurd rfl hXb
    | @step b₁ p₁ hp' ha'' =>
      obtain ⟨pe₀, -, hstf⟩ := valid_step_facts C.hvf C.hesk
      have hrt₁ := path_reach C.hvf C.hesk hx.choose_spec
      have hne_e : X.skel.id ≠ C.e₀.skel.id := by
        intro he'; change X.id = C.e₀.id at he'; rw [← hXid, he'] at hp'
        have hn : C.Tf.idom.find? C.e₀.id = none := (Steps.DomTree.valid_entry_core C.hvf C.hesk).2
        rw [hn] at hp'; cases hp'
      obtain ⟨d', kb', kd', hid', hkb', hkd', -, -, hlt', -⟩ :=
        hstf X.skel (List.mem_map_of_mem hX) (by change (C.Tf.reach.find? X.id).isSome = true; rwa [hXid]) hne_e
      change C.Tf.idom.find? X.id = some d' at hid'
      rw [hXid, hp'] at hid'; cases hid'
      obtain ⟨bs₂, hp₂, -⟩ := path_prefix hx.choose_spec
        (Steps.DomTree.dominates C.hvf C.hesk hx.choose_spec (.step hp' .refl))
      have hle' := C.anc_post_le ha'' ⟨bs₂, hp₂⟩
      simp only [H.HBlock.skel, hXid] at hkb'
      simp only [hkb', hkd', Option.getD_some] at hle' ⊢; omega
  omega

/-- SSA check for phi incoming operands of any reachable block `X` in `C.fT`. -/
theorem ssa_phi (C : SimpleCtx) {X : HBlock} (hX : X ∈ C.f.blocks)
    (hrtX : (C.Tf.reach.find? X.id).isSome = true)
    (phi : Phi) (hφ : phi ∈ (if X.id == C.b.id then C.b' else X).phis.map (mapPhi C.sub))
    (op : Operand × Nat) (hop : op ∈ phi.incoming)
    (hrop' : (C.T'.reach.find? op.2).isSome = true) :
    Steps.phiUseOkE C.DT C.T' op.2 op.1 = true := by
  have hrop : C.inR op.2 := ((mkDomTree_reach C.hfnd ..).mp hrop').2
  have hrtP : (C.Tf.reach.find? op.2).isSome = true := path_reach C.hvf C.hesk hrop.choose_spec
  have hXphis : (if X.id == C.b.id then C.b' else X).phis = X.phis := by
    by_cases hXb : X.id = C.b.id
    · have hXe : X = C.b := by
        have h1 := block_of_mem C.hpf hX; have h2 := block_of_mem C.hpf C.hbm
        rw [hXb] at h1; rw [h1] at h2; exact Option.some.inj h2
      rw [hXe]; simp [C.b'_phis]
    · simp [hXb]
  rw [hXphis, List.mem_map] at hφ
  obtain ⟨φ₀, hφ₀, rfl⟩ := hφ
  simp only [mapPhi, List.mem_map] at hop
  obtain ⟨⟨o₀, p⟩, hp_mem, rfl⟩ := hop
  obtain ⟨hphX, -, -⟩ := Steps.ssa_block (hPreWith_ssa C.hpf) (List.mem_map_of_mem hX) hrtX
  have hpuo := hphX φ₀ hφ₀ (o₀, p) hp_mem hrtP
  cases ho0 : o₀ with
  | imm => rfl
  | var v =>
    rw [ho0] at hpuo
    have hdom := Steps.phiUseOkE_sound_of_check C.hfnd (Steps.DomTree.valid_eulerCheck C.hvf) hpuo
    by_cases hvr : v ∈ C.rs.map (·.1)
    · have ha_bp : C.Tf.Anc C.b.id p := by
        rcases hdom with hp | ⟨d, ha, bk, hbk, hdef⟩
        · obtain ⟨pp, hpp, rfl⟩ := List.mem_map.mp hp
          exact absurd hvr ((call_unique C.hpf C.hbm C.hbody).2.1 pp hpp)
        · rw [skel_block?] at hbk
          obtain ⟨Bd, hBd, rfl⟩ := Option.map_eq_some_iff.mp hbk
          have hBdm := List.mem_of_find?_eq_some hBd
          have hBdid : Bd.id = d := by simpa using List.find?_some hBd
          by_cases hdb : d = C.b.id
          · exact hdb ▸ ha
          · exfalso
            rcases hdef with hph | ⟨s₀, hs₀, hv⟩
            · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
              exact (call_unique C.hpf C.hbm C.hbody).2.2.1 Bd hBdm φ hφ hvr
            · simp only [H.HBlock.skel, List.mem_map] at hs₀
              obtain ⟨s₁, hs₁, rfl⟩ := hs₀
              obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
              exact (call_unique C.hpf C.hbm C.hbody).2.2.2.1 Bd hBdm (hBdid.symm ▸ hdb) s₁ hs₁ dd hdd hvr
      have hrb_inR : C.inR C.b.id := by
        obtain ⟨bs', hp', -⟩ := path_prefix hrop.choose_spec
          (Steps.DomTree.dominates C.hvf C.hesk hrop.choose_spec ha_bp)
        exact ⟨bs', hp'⟩
      rcases C.hb'_cases with ⟨os, hos, hempty, hb'eq, -⟩ | ⟨os, hos, hb'eq, -⟩ | ⟨_, _, hno, _, _⟩
      · have hA := (C.hres_simple hrb_inR hvr).1 os hos hempty hb'eq
        cases hsubv : C.sub (.var v) with
        | imm => rfl
        | var y =>
          rw [hsubv] at hA
          refine phiUseOkE_of_anc rfl p (.var y) ?_
          rcases hA with h | h | ⟨j, -, h⟩ | ⟨d, _, had, h | ⟨j, h⟩⟩
          · exact .inl h
          · exact .inr (.inl ⟨C.b.id, h, (C.hrest.2 ha_bp hrop).2⟩)
          · exact .inr (.inr ⟨C.b.id, j, h, (C.hrest.2 ha_bp hrop).2⟩)
          · exact .inr (.inl ⟨d, h, (C.hrest.2 (had.trans ha_bp) hrop).2⟩)
          · exact .inr (.inr ⟨d, j, h, (C.hrest.2 (had.trans ha_bp) hrop).2⟩)
      · have hA := (C.hres_simple hrb_inR hvr).2 os hos hb'eq
        cases hsubv : C.sub (.var v) with
        | imm => rfl
        | var y =>
          rw [hsubv] at hA
          refine phiUseOkE_of_anc rfl p (.var y) ?_
          rcases hA with h | h | ⟨j, -, h⟩ | ⟨d, _, had, h | ⟨j, h⟩⟩
          · exact .inl h
          · exact .inr (.inl ⟨C.b.id, h, (C.hrest.2 ha_bp hrop).2⟩)
          · exact .inr (.inr ⟨C.b.id, j, h, (C.hrest.2 ha_bp hrop).2⟩)
          · exact .inr (.inl ⟨d, h, (C.hrest.2 (had.trans ha_bp) hrop).2⟩)
          · exact .inr (.inr ⟨d, j, h, (C.hrest.2 (had.trans ha_bp) hrop).2⟩)
      · exfalso
        have hp_ne_b : p ≠ C.b.id := by
          intro he; subst he
          obtain ⟨_, _, _, _, hfblk⟩ := cfgOk_spec (hPreWith_cfgOk C.hpf)
          obtain ⟨bp, hbp, hbpid, hbsucc⟩ :=
            (((hfblk X.skel (List.mem_map_of_mem hX)).2 φ₀ hφ₀).2 C.b.id).mp (List.mem_map_of_mem hp_mem)
          rw [skel_blocks, List.mem_map] at hbp
          obtain ⟨Bp, hBp, rfl⟩ := hbp
          have hBpe : Bp = C.b := by
            have h1 := block_of_mem C.hpf hBp; have h2 := block_of_mem C.hpf C.hbm
            have : Bp.id = C.b.id := hbpid
            rw [this] at h1; rw [h1] at h2; exact Option.some.inj h2
          rw [hBpe] at hbsucc; simp [H.HBlock.skel, skel_succs, hno] at hbsucc
        exact C.hnot_anc_b_st hno hrop hp_ne_b ha_bp
    · rw [show C.sub (.var v) = .var v from subst_var_other hvr]
      refine phiUseOkE_of_anc rfl p (.var v) ?_
      rcases hdom with hp | ⟨d, ha, hdef⟩
      · obtain ⟨pp, hpp, rfl⟩ := List.mem_map.mp hp; exact .inl (C.hDT_param hpp)
      · by_cases hdb : d = C.b.id
        · subst hdb
          obtain ⟨bk, hbk, hdefb⟩ := hdef
          rw [skel_block?, block_of_mem C.hpf C.hbm] at hbk; cases hbk
          rcases hdefb with hph | ⟨s₀, hs₀, hdv⟩
          · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
            exact .inr (.inl ⟨C.b.id, C.hDT_b_phi hφ, (C.hrest.2 ha hrop).2⟩)
          · simp only [H.HBlock.skel, List.mem_map] at hs₀
            obtain ⟨s₁, hs₁, rfl⟩ := hs₀
            obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hdv
            rw [C.hbody] at hs₁
            rcases List.mem_append.mp hs₁ with hpre | hrest_b
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpre
              have hbp : C.b'.body[j]? = some C.pre[j] := by
                rcases C.hb'_cases with ⟨_, _, _, hb'eq, -⟩ | ⟨_, _, hb'eq, -⟩ | ⟨_, _, _, hb'eq, -⟩
                · rw [hb'eq]; dsimp only; rw [List.getElem?_append_left hj]; exact List.getElem?_eq_getElem hj
                · rw [hb'eq]; dsimp only; rw [List.append_assoc, List.getElem?_append_left hj]; exact List.getElem?_eq_getElem hj
                · rw [hb'eq]; dsimp only; rw [List.getElem?_append_left hj]; exact List.getElem?_eq_getElem hj
              exact .inr (.inr ⟨C.b.id, j, C.hDT_b_stmt hbp hdd, (C.hrest.2 ha hrop).2⟩)
            · rcases List.mem_cons.mp hrest_b with rfl | hpost
              · exact absurd (List.mem_map_of_mem hdd) hvr
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpost
                rcases C.hb'_cases with ⟨_, _, _, hb'eq, -⟩ | ⟨_, _, hb'eq, -⟩ | ⟨_, _, hno, _, _⟩
                · have hbp : C.b'.body[C.pre.length + j]? = some C.post[j] := by
                    rw [hb'eq]; dsimp only
                    rw [List.getElem?_append_right (Nat.le_add_right _ _)]
                    simp only [Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem hj
                  exact .inr (.inr ⟨C.b.id, C.pre.length + j, C.hDT_b_stmt hbp hdd, (C.hrest.2 ha hrop).2⟩)
                · have hbp : C.b'.body[C.pre.length + C.body.length + j]? = some C.post[j] := by
                    rw [hb'eq]; dsimp only
                    rw [List.getElem?_append_right (by simp [body])]
                    simp only [List.length_append, List.length_map, body, Nat.add_sub_cancel_left]
                    exact List.getElem?_eq_getElem hj
                  exact .inr (.inr ⟨C.b.id, C.pre.length + C.body.length + j, C.hDT_b_stmt hbp hdd, (C.hrest.2 ha hrop).2⟩)
                · exfalso
                  have hp_ne_b : p ≠ C.b.id := by
                    intro he; subst he
                    obtain ⟨_, _, _, _, hfblk⟩ := cfgOk_spec (hPreWith_cfgOk C.hpf)
                    obtain ⟨bp, hbp, hbpid, hbsucc⟩ :=
                      (((hfblk X.skel (List.mem_map_of_mem hX)).2 φ₀ hφ₀).2 C.b.id).mp (List.mem_map_of_mem hp_mem)
                    rw [skel_blocks, List.mem_map] at hbp
                    obtain ⟨Bp, hBp, rfl⟩ := hbp
                    have hBpe : Bp = C.b := by
                      have h1 := block_of_mem C.hpf hBp; have h2 := block_of_mem C.hpf C.hbm
                      have : Bp.id = C.b.id := hbpid
                      rw [this] at h1; rw [h1] at h2; exact Option.some.inj h2
                    rw [hBpe] at hbsucc; simp [H.HBlock.skel, skel_succs, hno] at hbsucc
                  exact C.hnot_anc_b_st hno hrop hp_ne_b ha
        · rcases C.hDT_caller_ne_b hdef hdb with h | ⟨j, h⟩
          · exact .inr (.inl ⟨d, h, (C.hrest.2 ha hrop).2⟩)
          · exact .inr (.inr ⟨d, j, h, (C.hrest.2 ha hrop).2⟩)

/-- SSA check for the call block `b'` in `C.fT`. -/
theorem ssa_b (C : SimpleCtx) (hrb : C.inR C.b.id) :
    let blk := (⟨C.b'.id, C.b'.phis.map (mapPhi C.sub), C.b'.body.map (HStmt.mapOps C.sub), C.b'.term.mapOps C.sub⟩ : HBlock).skel
    (∀ phi ∈ blk.phis, ∀ op ∈ phi.incoming, (C.T'.reach.find? op.2).isSome = true →
      Steps.phiUseOkE C.DT C.T' op.2 op.1 = true) ∧
    (∀ k s_k, blk.body[k]? = some s_k → ∀ o ∈ s_k.inst.args,
      Steps.useOkE C.DT C.T' blk.id k o = true) ∧
    (∀ o ∈ blk.term.args, Steps.useOkE C.DT C.T' blk.id blk.body.length o = true) := by
  have hrb_f : (C.Tf.reach.find? C.b.id).isSome = true := path_reach C.hvf C.hesk hrb.choose_spec
  obtain ⟨-, hbdb, htmb⟩ := Steps.ssa_block (hPreWith_ssa C.hpf) (List.mem_map_of_mem C.hbm) hrb_f
  have hBr : (C.Tg.reach.find? C.B.id).isSome = true := (Steps.DomTree.valid_entry_core C.hvg C.hgesk).1
  obtain ⟨-, hbdB, htmB⟩ := Steps.ssa_block (hPreWith_ssa C.hpg)
    (List.mem_map_of_mem (by rw [C.hgb]; exact List.mem_cons_self ..)) hBr
  have hpre_use : ∀ {k : Nat} {s₀ : HStmt}, C.pre[k]? = some s₀ → ∀ o₀ ∈ s₀.inst.skel.args,
      Steps.useOkE C.DT C.T' C.b.id k (C.sub o₀) = true := by
    intro k s₀ hs₀ o₀ ho₀
    have hkl : k < C.pre.length := (List.getElem?_eq_some_iff.mp hs₀).1
    have hgetb : C.b.body[k]? = some s₀ := by rw [C.hbody, List.getElem?_append_left hkl]; exact hs₀
    have huo := hbdb k ⟨s₀.dsts, s₀.inst.skel⟩ (by simp [List.getElem?_map, hgetb]) o₀ ho₀
    cases ho1 : o₀ with
    | imm => rfl
    | var v =>
      rw [ho1] at huo
      have hdom := Steps.useOkE_sound C.hfnd C.hvf huo
      have hvnr : v ∉ C.rs.map (·.1) := by
        intro hvr
        rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, hj, s', hs', hv⟩⟩ | ⟨d, hne, -, bk, hbk, hdef⟩
        · obtain ⟨pp, hpp, rfl⟩ := List.mem_map.mp hp
          exact (call_unique C.hpf C.hbm C.hbody).2.1 pp hpp hvr
        · rw [skel_block?, block_of_mem C.hpf C.hbm] at hbk; cases hbk
          obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
          exact (call_unique C.hpf C.hbm C.hbody).2.2.1 C.b C.hbm φ hφ hvr
        · rw [skel_block?, block_of_mem C.hpf C.hbm] at hbk; cases hbk
          simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs'
          obtain ⟨s₂, hs₂, rfl⟩ := hs'
          have hs₂' : s₂ ∈ C.pre := by
            rw [C.hbody, List.getElem?_append_left (by omega)] at hs₂; exact List.mem_of_getElem? hs₂
          obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
          exact (call_unique C.hpf C.hbm C.hbody).2.2.2.2 s₂ (List.mem_append_left _ hs₂') dd hdd hvr
        · rw [skel_block?] at hbk
          obtain ⟨Bd, hBd, rfl⟩ := Option.map_eq_some_iff.mp hbk
          have hBdm := List.mem_of_find?_eq_some hBd
          have hBdid : Bd.id = d := by simpa using List.find?_some hBd
          rcases hdef with hph | ⟨s', hs', hv⟩
          · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
            exact (call_unique C.hpf C.hbm C.hbody).2.2.1 Bd hBdm φ hφ hvr
          · simp only [H.HBlock.skel, List.mem_map] at hs'
            obtain ⟨s₂, hs₂, rfl⟩ := hs'
            obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
            exact (call_unique C.hpf C.hbm C.hbody).2.2.2.1 Bd hBdm (hBdid.symm ▸ hne) s₂ hs₂ dd hdd hvr
      rw [show C.sub (.var v) = .var v from subst_var_other hvnr]
      refine useOkE_of_anc rfl C.b.id k (.var v) ?_
      rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, hj, s', hs', hv⟩⟩ | ⟨d, hne, ha, hdef⟩
      · obtain ⟨pp, hpp, rfl⟩ := List.mem_map.mp hp; exact .inl (C.hDT_param hpp)
      · rw [skel_block?, block_of_mem C.hpf C.hbm] at hbk; cases hbk
        obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
        exact .inr (.inl ⟨C.b.id, C.hDT_b_phi hφ, .inl rfl⟩)
      · rw [skel_block?, block_of_mem C.hpf C.hbm] at hbk; cases hbk
        simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs'
        obtain ⟨s₂, hs₂, rfl⟩ := hs'
        have hs₂' : C.pre[j]? = some s₂ := by
          rw [C.hbody, List.getElem?_append_left (by omega)] at hs₂; exact hs₂
        obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
        have hbp : C.b'.body[j]? = some s₂ := by
          rcases C.hb'_cases with ⟨_, _, _, hb'eq, -⟩ | ⟨_, _, hb'eq, -⟩ | ⟨_, _, _, hb'eq, -⟩
          · rw [hb'eq]; dsimp only; rw [List.getElem?_append_left (by omega)]; exact hs₂'
          · rw [hb'eq]; dsimp only; rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact hs₂'
          · rw [hb'eq]; dsimp only; rw [List.getElem?_append_left (by omega)]; exact hs₂'
        exact .inr (.inr ⟨C.b.id, j, C.hDT_b_stmt hbp hdd, .inl ⟨rfl, hj⟩⟩)
      · rcases C.hDT_caller_ne_b hdef hne with h | ⟨j, h⟩
        · exact .inr (.inl ⟨d, h, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
        · exact .inr (.inr ⟨d, j, h, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
  have hbody_use : ∀ {k_g : Nat} (hk_not_remove : ∀ os, C.B.term = .base (.ret os) → C.B.body = [] → False)
      {o₀ : Operand} (hu_g : Steps.useOkE (Steps.defsOf C.g.skel) C.Tg C.B.id k_g o₀ = true),
      Steps.useOkE C.DT C.T' C.b.id (C.pre.length + k_g) (C.sub (C.σ o₀)) = true := by
    intro k_g hk_nr o₀ hu_g
    have hsig_eq : C.sub (C.σ o₀) = C.σ o₀ := by
      refine C.hsub_sigma hrb_f o₀ ?_
      cases ho1 : o₀ with
      | imm n w => exact .inl ⟨n, w, rfl⟩
      | var x =>
        by_cases hxp : x ∈ C.g.params.map (·.1)
        · exact .inr (.inl ⟨x, rfl, hxp⟩)
        · rw [ho1] at hu_g
          have hdomx := Steps.useOkE_sound C.hgnd C.hvg hu_g
          have hgbB : C.g.block? C.B.id = some C.B := by simp [HFunc.block?, C.hgb]
          rcases hdomx with hxp' | ⟨blkg, hblkg, hph | ⟨j', -, sg, hsg, hdx⟩⟩ | ⟨dg, hne, -, blkg, hblkg, -⟩
          · exact absurd hxp' hxp
          · rw [skel_block?, hgbB] at hblkg; cases hblkg; simp [H.HBlock.skel, C.B_phis] at hph
          · rw [skel_block?, hgbB] at hblkg; cases hblkg
            simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hsg
            obtain ⟨s₀, hs₀, rfl⟩ := hsg
            obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hdx
            exact .inr (.inr ⟨dd.1, rfl, hxp, C.hdstsB s₀ (List.mem_of_getElem? hs₀) dd hdd⟩)
          · rw [skel_block?] at hblkg
            obtain ⟨Bg, hBg, -⟩ := Option.map_eq_some_iff.mp hblkg
            have hBgm := List.mem_of_find?_eq_some hBg
            rw [C.hgb, List.mem_singleton] at hBgm
            have hBgi : Bg.id = dg := by simpa using List.find?_some hBg
            rw [hBgm] at hBgi
            exact absurd hBgi.symm hne
    rw [hsig_eq]
    rcases C.hsigma_use hrb k_g o₀ hu_g with hA | ⟨j', hj', s₀, hs₀, dd, hdd, hsig⟩
    · cases hso : C.σ o₀ with
      | imm => rfl
      | var y =>
        rw [hso] at hA
        refine useOkE_of_anc rfl C.b.id (C.pre.length + k_g) (.var y) ?_
        rcases hA with h | h | ⟨j, hj, h⟩ | ⟨d, hne, ha, h | ⟨j, h⟩⟩
        · exact .inl h
        · exact .inr (.inl ⟨C.b.id, h, .inl rfl⟩)
        · exact .inr (.inr ⟨C.b.id, j, h, .inl ⟨rfl, by omega⟩⟩)
        · exact .inr (.inl ⟨d, h, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
        · exact .inr (.inr ⟨d, j, h, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
    · rw [hsig]
      refine useOkE_of_anc rfl C.b.id (C.pre.length + k_g) (.var (C.ν dd.1)) ?_
      exact .inr (.inr ⟨C.b.id, C.pre.length + j', C.hDT_body_stmt hs₀ hdd hk_nr, .inl ⟨rfl, by omega⟩⟩)
  have hpost_use : ∀ (pad : Nat)
      (hpad_eq : C.b' = ⟨C.b.id, C.b.phis, C.pre ++ C.post, C.b.term⟩ ∧ pad = 0 ∨
                 C.b' = ⟨C.b.id, C.b.phis, C.pre ++ C.body ++ C.post, C.b.term⟩ ∧ pad = C.body.length)
      (hret_ex : ∃ os, C.B.term = .base (.ret os) ∧ (pad = 0 → C.B.body = []))
      {k : Nat} {o₀ : Operand}
      (huo : Steps.useOkE (Steps.defsOf C.f.skel) C.Tf C.b.id (C.pre.length + 1 + k) o₀ = true),
      Steps.useOkE C.DT C.T' C.b.id (C.pre.length + pad + k) (C.sub o₀) = true := by
    intro pad hpad_eq hret_ex k o₀ huo
    cases ho1 : o₀ with
    | imm => rfl
    | var v =>
      rw [ho1] at huo
      by_cases hvr : v ∈ C.rs.map (·.1)
      · obtain ⟨os, hos, hemp⟩ := hret_ex
        rcases hpad_eq with ⟨hb'eq, rfl⟩ | ⟨hb'eq, rfl⟩
        · have hA := (C.hres_simple hrb hvr).1 os hos (hemp rfl) hb'eq
          cases hsubv : C.sub (.var v) with
          | imm => rfl
          | var y =>
            rw [hsubv] at hA
            refine useOkE_of_anc rfl C.b.id (C.pre.length + 0 + k) (.var y) ?_
            rcases hA with h | h | ⟨j, hj, h⟩ | ⟨d, hne, ha, h | ⟨j, h⟩⟩
            · exact .inl h
            · exact .inr (.inl ⟨C.b.id, h, .inl rfl⟩)
            · exact .inr (.inr ⟨C.b.id, j, h, .inl ⟨rfl, by omega⟩⟩)
            · exact .inr (.inl ⟨d, h, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
            · exact .inr (.inr ⟨d, j, h, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
        · have hA := (C.hres_simple hrb hvr).2 os hos hb'eq
          cases hsubv : C.sub (.var v) with
          | imm => rfl
          | var y =>
            rw [hsubv] at hA
            refine useOkE_of_anc rfl C.b.id (C.pre.length + C.body.length + k) (.var y) ?_
            rcases hA with h | h | ⟨j, hj, h⟩ | ⟨d, hne, ha, h | ⟨j, h⟩⟩
            · exact .inl h
            · exact .inr (.inl ⟨C.b.id, h, .inl rfl⟩)
            · exact .inr (.inr ⟨C.b.id, j, h, .inl ⟨rfl, by omega⟩⟩)
            · exact .inr (.inl ⟨d, h, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
            · exact .inr (.inr ⟨d, j, h, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
      · rw [show C.sub (.var v) = .var v from subst_var_other hvr]
        have hdom := Steps.useOkE_sound C.hfnd C.hvf huo
        refine useOkE_of_anc rfl C.b.id (C.pre.length + pad + k) (.var v) ?_
        rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, hj, s', hs', hv⟩⟩ | ⟨d, hne, ha, hdef⟩
        · obtain ⟨pp, hpp, rfl⟩ := List.mem_map.mp hp; exact .inl (C.hDT_param hpp)
        · rw [skel_block?, block_of_mem C.hpf C.hbm] at hbk; cases hbk
          obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
          exact .inr (.inl ⟨C.b.id, C.hDT_b_phi hφ, .inl rfl⟩)
        · rw [skel_block?, block_of_mem C.hpf C.hbm] at hbk; cases hbk
          simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs'
          obtain ⟨s₂, hs₂, rfl⟩ := hs'
          obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
          by_cases hjp : j < C.pre.length
          · have hs₂' : C.pre[j]? = some s₂ := by rw [C.hbody, List.getElem?_append_left hjp] at hs₂; exact hs₂
            have hbp : C.b'.body[j]? = some s₂ := by
              rcases hpad_eq with ⟨hb'eq, rfl⟩ | ⟨hb'eq, rfl⟩
              · rw [hb'eq]; dsimp only; rw [List.getElem?_append_left hjp]; exact hs₂'
              · rw [hb'eq]; dsimp only; rw [List.append_assoc, List.getElem?_append_left hjp]; exact hs₂'
            exact .inr (.inr ⟨C.b.id, j, C.hDT_b_stmt hbp hdd, .inl ⟨rfl, by omega⟩⟩)
          · by_cases hje : j = C.pre.length
            · subst hje
              rw [C.hbody, List.getElem?_append_right (Nat.le_refl _)] at hs₂
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hs₂
              subst hs₂; exact absurd (List.mem_map_of_mem hdd) hvr
            · have hs₂' : C.post[j - C.pre.length - 1]? = some s₂ := by
                rw [C.hbody, List.getElem?_append_right (by omega)] at hs₂
                have hsub1 : j - C.pre.length = (j - C.pre.length - 1) + 1 := by omega
                rw [hsub1, List.getElem?_cons_succ] at hs₂; exact hs₂
              have hbp : C.b'.body[C.pre.length + pad + (j - C.pre.length - 1)]? = some s₂ := by
                rcases hpad_eq with ⟨hb'eq, rfl⟩ | ⟨hb'eq, rfl⟩
                · rw [hb'eq]; dsimp only; simp only [Nat.add_zero]
                  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
                  simp only [Nat.add_sub_cancel_left]; exact hs₂'
                · rw [hb'eq]; dsimp only
                  rw [List.getElem?_append_right (by simp)]
                  simp only [List.length_append, Nat.add_sub_cancel_left]; exact hs₂'
              exact .inr (.inr ⟨C.b.id, C.pre.length + pad + (j - C.pre.length - 1),
                C.hDT_b_stmt hbp hdd, .inl ⟨rfl, by omega⟩⟩)
        · rcases C.hDT_caller_ne_b hdef hne with h | ⟨j, h⟩
          · exact .inr (.inl ⟨d, h, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
          · exact .inr (.inr ⟨d, j, h, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
  dsimp only
  simp only [H.HBlock.skel, C.b'_id]
  refine ⟨fun phi hφ op hop hrop' => C.ssa_phi C.hbm hrb_f phi (by simp [hφ]) op hop hrop',
    fun k s_k hs_k o ho => ?_, fun o ho => ?_⟩
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at hs_k
    obtain ⟨s₁, ⟨s₀, hs₀, rfl⟩, rfl⟩ := hs_k
    simp only [HStmt.mapOps, HInst.skel_args_mapOps, List.mem_map] at ho
    obtain ⟨o₀, ho₀, rfl⟩ := ho
    rcases C.hb'_cases with ⟨os, hos, hemp, hb'eq, -⟩ | ⟨os, hos, hb'eq, -⟩ | ⟨_, hnr, _, hb'eq, -⟩
    · rw [hb'eq] at hs₀
      by_cases hkp : k < C.pre.length
      · rw [List.getElem?_append_left hkp] at hs₀
        exact hpre_use hs₀ o₀ ho₀
      · rw [List.getElem?_append_right (by omega)] at hs₀
        have hgetb : C.b.body[C.pre.length + 1 + (k - C.pre.length)]? = some s₀ := by
          rw [C.hbody, List.getElem?_append_right (by omega),
            show C.pre.length + 1 + (k - C.pre.length) - C.pre.length = (k - C.pre.length) + 1 by omega]
          simpa using hs₀
        have huo := hbdb (C.pre.length + 1 + (k - C.pre.length)) ⟨s₀.dsts, s₀.inst.skel⟩
          (by simp [List.getElem?_map, hgetb]) o₀ ho₀
        have h1 := hpost_use 0 (.inl ⟨hb'eq, rfl⟩) ⟨os, hos, fun _ => hemp⟩ huo
        rw [Nat.add_zero, show C.pre.length + (k - C.pre.length) = k by omega] at h1; exact h1
    · rw [hb'eq] at hs₀
      have hblen : C.body.length = C.B.body.length := List.length_map ..
      by_cases hkp : k < C.pre.length
      · rw [List.append_assoc, List.getElem?_append_left hkp] at hs₀
        exact hpre_use hs₀ o₀ ho₀
      · by_cases hkb : k < C.pre.length + C.body.length
        · rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left (by simp; omega)] at hs₀
          simp only [List.getElem?_map, Option.map_eq_some_iff] at hs₀
          obtain ⟨sg, hsg, rfl⟩ := hs₀
          simp only [copyStmt, HInst.skel_args_mapOps, List.mem_map] at ho₀
          obtain ⟨og, hog, rfl⟩ := ho₀
          have hu_g := hbdB (k - C.pre.length) ⟨sg.dsts, sg.inst.skel⟩ (by simp [List.getElem?_map, hsg]) og hog
          have h1 := hbody_use (fun _ _ hemp => by
            have hlt := (List.getElem?_eq_some_iff.mp hsg).1; rw [hemp] at hlt; cases hlt) hu_g
          simpa [σ, show C.pre.length + (k - C.pre.length) = k by omega] using h1
        · rw [List.getElem?_append_right (by simp; omega)] at hs₀
          simp only [List.length_append] at hs₀
          have hgetb : C.b.body[C.pre.length + 1 + (k - (C.pre.length + C.body.length))]? = some s₀ := by
            rw [C.hbody, List.getElem?_append_right (by omega),
              show C.pre.length + 1 + (k - (C.pre.length + C.body.length)) - C.pre.length =
                (k - (C.pre.length + C.body.length)) + 1 by omega]
            simpa [body] using hs₀
          have huo := hbdb (C.pre.length + 1 + (k - (C.pre.length + C.body.length))) ⟨s₀.dsts, s₀.inst.skel⟩
            (by simp [List.getElem?_map, hgetb]) o₀ ho₀
          have h1 := hpost_use C.body.length (.inr ⟨hb'eq, rfl⟩) ⟨os, hos, fun h => by
            simp [body] at h; exact h⟩ huo
          simpa [show C.pre.length + C.body.length + (k - (C.pre.length + C.body.length)) = k by omega] using h1
    · rw [hb'eq] at hs₀
      by_cases hkp : k < C.pre.length
      · rw [List.getElem?_append_left hkp] at hs₀
        exact hpre_use hs₀ o₀ ho₀
      · rw [List.getElem?_append_right (by omega)] at hs₀
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hs₀
        obtain ⟨sg, hsg, rfl⟩ := hs₀
        simp only [copyStmt, HInst.skel_args_mapOps, List.mem_map] at ho₀
        obtain ⟨og, hog, rfl⟩ := ho₀
        have hu_g := hbdB (k - C.pre.length) ⟨sg.dsts, sg.inst.skel⟩ (by simp [List.getElem?_map, hsg]) og hog
        have h1 := hbody_use (fun os hos _ => hnr os hos) hu_g
        simpa [σ, show C.pre.length + (k - C.pre.length) = k by omega] using h1
  · simp only [HTerm.skel_args_mapOps, List.mem_map, List.length_map] at ho ⊢
    obtain ⟨o₀, ho₀, rfl⟩ := ho
    rcases C.hb'_cases with ⟨os, hos, hemp, hb'eq, -⟩ | ⟨os, hos, hb'eq, -⟩ | ⟨_, hnr, _, hb'eq, -⟩
    · rw [hb'eq] at ho₀ ⊢
      have huo := htmb o₀ ho₀
      have hlen : C.b.body.length = C.pre.length + 1 + C.post.length := by rw [C.hbody]; simp; omega
      simp only [List.length_map, hlen] at huo
      have h1 := hpost_use 0 (.inl ⟨hb'eq, rfl⟩) ⟨os, hos, fun _ => hemp⟩ huo
      simpa [List.length_append] using h1
    · rw [hb'eq] at ho₀ ⊢
      have huo := htmb o₀ ho₀
      have hlen : C.b.body.length = C.pre.length + 1 + C.post.length := by rw [C.hbody]; simp; omega
      simp only [List.length_map, hlen] at huo
      have h1 := hpost_use C.body.length (.inr ⟨hb'eq, rfl⟩) ⟨os, hos, fun h => by
        simp [body] at h; exact h⟩ huo
      simpa [List.length_append, List.length_map, body, Nat.add_assoc] using h1
    · rw [hb'eq] at ho₀ ⊢
      simp only [HTerm.skel_args_mapOps, List.mem_map] at ho₀
      obtain ⟨og, hog, rfl⟩ := ho₀
      have hu_g := htmB og hog
      simp only [List.length_map] at hu_g
      have h1 := hbody_use (fun os hos _ => hnr os hos) hu_g
      simpa [σ, List.length_append] using h1

/-- SSA check for any non-call reachable block `X` (`X.id ≠ C.b.id`) in `C.fT`. -/
theorem ssa_other (C : SimpleCtx) {X : HBlock} (hX : X ∈ C.f.blocks) (hXb : X.id ≠ C.b.id)
    (hrb : C.inR X.id) :
    let blk := (⟨X.id, X.phis.map (mapPhi C.sub), X.body.map (HStmt.mapOps C.sub), X.term.mapOps C.sub⟩ : HBlock).skel
    (∀ phi ∈ blk.phis, ∀ op ∈ phi.incoming, (C.T'.reach.find? op.2).isSome = true →
      Steps.phiUseOkE C.DT C.T' op.2 op.1 = true) ∧
    (∀ k s_k, blk.body[k]? = some s_k → ∀ o ∈ s_k.inst.args,
      Steps.useOkE C.DT C.T' blk.id k o = true) ∧
    (∀ o ∈ blk.term.args, Steps.useOkE C.DT C.T' blk.id blk.body.length o = true) := by
  have hrb_f : (C.Tf.reach.find? X.id).isSome = true := path_reach C.hvf C.hesk hrb.choose_spec
  obtain ⟨-, hbdX, htmX⟩ := Steps.ssa_block (hPreWith_ssa C.hpf) (List.mem_map_of_mem hX) hrb_f
  have hsub_other : ∀ {k : Nat} {o₀ : Operand},
      Steps.useOkE (Steps.defsOf C.f.skel) C.Tf X.id k o₀ = true →
      Steps.useOkE C.DT C.T' X.id k (C.sub o₀) = true := by
    intro k o₀ huo
    cases ho1 : o₀ with
    | imm => rfl
    | var v =>
      rw [ho1] at huo
      have hdom := Steps.useOkE_sound C.hfnd C.hvf huo
      by_cases hvr : v ∈ C.rs.map (·.1)
      · have ha_bX : C.Tf.Anc C.b.id X.id := by
          rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, -, s', hs', hv⟩⟩ | ⟨d, -, ha, bk, hbk, hdef⟩
          · obtain ⟨pp, hpp, rfl⟩ := List.mem_map.mp hp
            exact absurd hvr ((call_unique C.hpf C.hbm C.hbody).2.1 pp hpp)
          · rw [skel_block?, block_of_mem C.hpf hX] at hbk; cases hbk
            obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
            exact absurd hvr ((call_unique C.hpf C.hbm C.hbody).2.2.1 X hX φ hφ)
          · rw [skel_block?, block_of_mem C.hpf hX] at hbk; cases hbk
            simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs'
            obtain ⟨s₂, hs₂, rfl⟩ := hs'
            obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
            exact absurd hvr ((call_unique C.hpf C.hbm C.hbody).2.2.2.1 X hX hXb s₂ (List.mem_of_getElem? hs₂) dd hdd)
          · rw [skel_block?] at hbk
            obtain ⟨Bd, hBd, rfl⟩ := Option.map_eq_some_iff.mp hbk
            have hBdm := List.mem_of_find?_eq_some hBd
            have hBdid : Bd.id = d := by simpa using List.find?_some hBd
            by_cases hdb : d = C.b.id
            · exact hdb ▸ ha
            · exfalso
              rcases hdef with hph | ⟨s', hs', hv⟩
              · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
                exact (call_unique C.hpf C.hbm C.hbody).2.2.1 Bd hBdm φ hφ hvr
              · simp only [H.HBlock.skel, List.mem_map] at hs'
                obtain ⟨s₂, hs₂, rfl⟩ := hs'
                obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
                exact (call_unique C.hpf C.hbm C.hbody).2.2.2.1 Bd hBdm (hBdid.symm ▸ hdb) s₂ hs₂ dd hdd hvr
        have hrb_inR : C.inR C.b.id := by
          obtain ⟨bs', hp', -⟩ := path_prefix hrb.choose_spec
            (Steps.DomTree.dominates C.hvf C.hesk hrb.choose_spec ha_bX)
          exact ⟨bs', hp'⟩
        rcases C.hb'_cases with ⟨os, hos, hemp, hb'eq, -⟩ | ⟨os, hos, hb'eq, -⟩ | ⟨_, _, hno, _, _⟩
        · have hA := (C.hres_simple hrb_inR hvr).1 os hos hemp hb'eq
          cases hsubv : C.sub (.var v) with
          | imm => rfl
          | var y =>
            rw [hsubv] at hA
            refine useOkE_of_anc rfl X.id k (.var y) ?_
            rcases hA with h | h | ⟨j, -, h⟩ | ⟨d, _, had, h | ⟨j, h⟩⟩
            · exact .inl h
            · exact .inr (.inl ⟨C.b.id, h, .inr ⟨Ne.symm hXb, (C.hrest.2 ha_bX hrb).2⟩⟩)
            · exact .inr (.inr ⟨C.b.id, j, h, .inr ⟨Ne.symm hXb, (C.hrest.2 ha_bX hrb).2⟩⟩)
            · by_cases hdX : d = X.id
              · exact .inr (.inl ⟨d, h, .inl hdX⟩)
              · exact .inr (.inl ⟨d, h, .inr ⟨hdX, (C.hrest.2 (had.trans ha_bX) hrb).2⟩⟩)
            · have hdX := C.anc_ne_of_strict hX hXb hrb hrb_inR had ha_bX
              exact .inr (.inr ⟨d, j, h, .inr ⟨hdX, (C.hrest.2 (had.trans ha_bX) hrb).2⟩⟩)
        · have hA := (C.hres_simple hrb_inR hvr).2 os hos hb'eq
          cases hsubv : C.sub (.var v) with
          | imm => rfl
          | var y =>
            rw [hsubv] at hA
            refine useOkE_of_anc rfl X.id k (.var y) ?_
            rcases hA with h | h | ⟨j, -, h⟩ | ⟨d, _, had, h | ⟨j, h⟩⟩
            · exact .inl h
            · exact .inr (.inl ⟨C.b.id, h, .inr ⟨Ne.symm hXb, (C.hrest.2 ha_bX hrb).2⟩⟩)
            · exact .inr (.inr ⟨C.b.id, j, h, .inr ⟨Ne.symm hXb, (C.hrest.2 ha_bX hrb).2⟩⟩)
            · by_cases hdX : d = X.id
              · exact .inr (.inl ⟨d, h, .inl hdX⟩)
              · exact .inr (.inl ⟨d, h, .inr ⟨hdX, (C.hrest.2 (had.trans ha_bX) hrb).2⟩⟩)
            · have hdX := C.anc_ne_of_strict hX hXb hrb hrb_inR had ha_bX
              exact .inr (.inr ⟨d, j, h, .inr ⟨hdX, (C.hrest.2 (had.trans ha_bX) hrb).2⟩⟩)
        · exact absurd ha_bX (C.hnot_anc_b_st hno hrb hXb)
      · rw [show C.sub (.var v) = .var v from subst_var_other hvr]
        refine useOkE_of_anc rfl X.id k (.var v) ?_
        rcases hdom with hp | ⟨bk, hbk, hph | ⟨j, hj, s', hs', hv⟩⟩ | ⟨d, hne, ha, hdef⟩
        · obtain ⟨pp, hpp, rfl⟩ := List.mem_map.mp hp; exact .inl (C.hDT_param hpp)
        · rw [skel_block?, block_of_mem C.hpf hX] at hbk; cases hbk
          obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
          exact .inr (.inl ⟨X.id, (C.hDT_other hX hXb).1 φ hφ, .inl rfl⟩)
        · rw [skel_block?, block_of_mem C.hpf hX] at hbk; cases hbk
          simp only [H.HBlock.skel, List.getElem?_map, Option.map_eq_some_iff] at hs'
          obtain ⟨s₂, hs₂, rfl⟩ := hs'
          obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hv
          exact .inr (.inr ⟨X.id, j, (C.hDT_other hX hXb).2 j s₂ hs₂ dd hdd, .inl ⟨rfl, hj⟩⟩)
        · by_cases hdb : d = C.b.id
          · subst hdb
            obtain ⟨bk, hbk, hdefb⟩ := hdef
            rw [skel_block?, block_of_mem C.hpf C.hbm] at hbk; cases hbk
            rcases hdefb with hph | ⟨s', hs', hdv⟩
            · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hph
              exact .inr (.inl ⟨C.b.id, C.hDT_b_phi hφ, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
            · simp only [H.HBlock.skel, List.mem_map] at hs'
              obtain ⟨s₂, hs₂, rfl⟩ := hs'
              obtain ⟨dd, hdd, rfl⟩ := List.mem_map.mp hdv
              rw [C.hbody] at hs₂
              rcases List.mem_append.mp hs₂ with hpre | hrest_b
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpre
                have hbp : C.b'.body[j]? = some C.pre[j] := by
                  rcases C.hb'_cases with ⟨_, _, _, hb'eq, -⟩ | ⟨_, _, hb'eq, -⟩ | ⟨_, _, _, hb'eq, -⟩
                  · rw [hb'eq]; dsimp only; rw [List.getElem?_append_left hj]; exact List.getElem?_eq_getElem hj
                  · rw [hb'eq]; dsimp only; rw [List.append_assoc, List.getElem?_append_left hj]; exact List.getElem?_eq_getElem hj
                  · rw [hb'eq]; dsimp only; rw [List.getElem?_append_left hj]; exact List.getElem?_eq_getElem hj
                exact .inr (.inr ⟨C.b.id, j, C.hDT_b_stmt hbp hdd, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
              · rcases List.mem_cons.mp hrest_b with rfl | hpost
                · exact absurd (List.mem_map_of_mem hdd) hvr
                · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpost
                  rcases C.hb'_cases with ⟨_, _, _, hb'eq, -⟩ | ⟨_, _, hb'eq, -⟩ | ⟨_, _, hno, _, _⟩
                  · have hbp : C.b'.body[C.pre.length + j]? = some C.post[j] := by
                      rw [hb'eq]; dsimp only
                      rw [List.getElem?_append_right (Nat.le_add_right _ _)]
                      simp only [Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem hj
                    exact .inr (.inr ⟨C.b.id, C.pre.length + j, C.hDT_b_stmt hbp hdd, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
                  · have hbp : C.b'.body[C.pre.length + C.body.length + j]? = some C.post[j] := by
                      rw [hb'eq]; dsimp only
                      rw [List.getElem?_append_right (by simp [body])]
                      simp only [List.length_append, List.length_map, body, Nat.add_sub_cancel_left]
                      exact List.getElem?_eq_getElem hj
                    exact .inr (.inr ⟨C.b.id, C.pre.length + C.body.length + j, C.hDT_b_stmt hbp hdd, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
                  · exact absurd ha (C.hnot_anc_b_st hno hrb hXb)
          · rcases C.hDT_caller_ne_b hdef hdb with h | ⟨j, h⟩
            · exact .inr (.inl ⟨d, h, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
            · exact .inr (.inr ⟨d, j, h, .inr ⟨hne, (C.hrest.2 ha hrb).2⟩⟩)
  dsimp only
  simp only [H.HBlock.skel]
  refine ⟨fun phi hφ op hop hrop' => C.ssa_phi hX hrb_f phi (by simp [hXb, hφ]) op hop hrop',
    fun k s_k hs_k o ho => ?_, fun o ho => ?_⟩
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at hs_k
    obtain ⟨s₁, ⟨s₀, hs₀, rfl⟩, rfl⟩ := hs_k
    simp only [HStmt.mapOps, HInst.skel_args_mapOps, List.mem_map] at ho
    obtain ⟨o₀, ho₀, rfl⟩ := ho
    exact hsub_other (hbdX k ⟨s₀.dsts, s₀.inst.skel⟩ (by simp [List.getElem?_map, hs₀]) o₀ ho₀)
  · simp only [HTerm.skel_args_mapOps, List.mem_map, List.length_map] at ho ⊢
    obtain ⟨o₀, ho₀, rfl⟩ := ho
    exact hsub_other (by simpa [H.HBlock.skel] using htmX o₀ ho₀)

end SimpleCtx

/-- Preservation of `hPreWith` across a simple site (`remove`, `splice`, `spliceTerm`). -/
theorem simple_preserves_hPreWith {structs : List (String × List Ty)} {f g f' : HFunc}
    {Tf Tg : Steps.DomTree} {s : InlineSite}
    (hpf : hPreWith f.skel Tf = true) (hpg : hPreWith g.skel Tg = true)
    (hns : s.shape ≠ .full) (hr : rebuild structs f g s = .ok f') :
    ∃ Tf', hPreWith f'.skel Tf' = true := by
  classical
  obtain ⟨b, pre, rs, args, post, n, B, b', hgb, hbl, hbody, harity, hvf_runs, hdstsB,
    hret_spec, hnoret_spec, hb'_cases, hf'_eq⟩ := simple_extract hns hr
  obtain ⟨ef, hef, -, -, -⟩ := cfgOk_spec (hPreWith_cfgOk hpf)
  rw [skel_blocks, List.head?_map] at hef
  obtain ⟨e₀, he₀, -⟩ := Option.map_eq_some_iff.mp hef
  let C : SimpleCtx :=
    ⟨f, g, Tf, Tg, s, b, pre, rs, args, post, n, B, b', e₀, hpf, hpg, hgb,
      List.mem_of_find?_eq_some hbl, hbody, harity, hvf_runs, hdstsB,
      hret_spec, hnoret_spec, hb'_cases, he₀⟩
  have hf'_eqC : f' = C.fT := hf'_eq
  rw [hf'_eqC]
  have hSameSuccs : C.fT.skel.blocks.map (fun bk => (bk.id, bk.term.succs)) =
      C.f.skel.blocks.map (fun bk => (bk.id, bk.term.succs)) := by
    simp only [SimpleCtx.fT, skel_blocks, List.map_map]
    refine List.map_congr_left fun X hX => ?_
    simp only [Function.comp_def, H.HBlock.skel, skel_succs, mapOps_succs]
    by_cases hXb : X.id = C.b.id
    · have hXe : X = C.b := by
        have h1 := block_of_mem C.hpf hX; have h2 := block_of_mem C.hpf C.hbm
        rw [hXb] at h1; rw [h1] at h2; exact Option.some.inj h2
      rw [hXe]; simp [C.b'_id, C.b'_succs]
    · simp [hXb]
  have hSameHead : C.fT.skel.blocks.head?.map (fun bk => (bk.id, bk.phis.isEmpty)) =
      C.f.skel.blocks.head?.map (fun bk => (bk.id, bk.phis.isEmpty)) := by
    simp only [SimpleCtx.fT, skel_blocks, List.head?_map, Option.map_map]
    cases hh : C.f.blocks.head? with
    | none => rfl
    | some e₁ =>
      simp only [Option.map_some, Option.some.injEq, Function.comp_def, H.HBlock.skel, Prod.mk.injEq]
      by_cases h : e₁.id = C.b.id
      · have hXe : e₁ = C.b := by
          have h1 := block_of_mem C.hpf (List.mem_of_mem_head? hh); have h2 := block_of_mem C.hpf C.hbm
          rw [h] at h1; rw [h1] at h2; exact Option.some.inj h2
        rw [hXe]; simp [C.b'_id, C.b'_phis]
      · simp [h]
  have hSamePhis : C.fT.skel.blocks.map (fun bk => (bk.id, bk.phis.map (fun φ => φ.incoming.map (·.2)))) =
      C.f.skel.blocks.map (fun bk => (bk.id, bk.phis.map (fun φ => φ.incoming.map (·.2)))) := by
    simp only [SimpleCtx.fT, skel_blocks, List.map_map]
    refine List.map_congr_left fun X hX => ?_
    simp only [Function.comp_def, H.HBlock.skel]
    have hmp : ∀ ps : List Phi, (ps.map (mapPhi C.sub)).map (fun φ => φ.incoming.map (·.2)) =
        ps.map (fun φ => φ.incoming.map (·.2)) := fun ps => by
      rw [List.map_map]; exact List.map_congr_left fun φ _ => by simp [mapPhi, List.map_map, Function.comp_def]
    by_cases hXb : X.id = C.b.id
    · have hXe : X = C.b := by
        have h1 := block_of_mem C.hpf hX; have h2 := block_of_mem C.hpf C.hbm
        rw [hXb] at h1; rw [h1] at h2; exact Option.some.inj h2
      rw [hXe]; simp [C.b'_id, C.b'_phis, hmp]
    · simp [hXb, hmp]
  have hcfg' : C.fT.skel.cfgOk = true :=
    cfgOk_of_same_cfg hSameHead hSameSuccs hSamePhis (hPreWith_cfgOk C.hpf)
  have hvalid' : C.T'.valid C.fT.skel = true := by
    refine domTree_valid_of_same_cfg ?_ hSameSuccs C.hrest.1
    have := congrArg (Option.map Prod.fst) hSameHead
    simpa [Option.map_map, Function.comp_def] using this
  have hssa' : Steps.ssa C.fT.skel C.T' = true := by
    refine ssa_intro C.hdef_nd rfl fun blk hblk hrb' => ?_
    have hrb : C.inR blk.id := ((mkDomTree_reach C.hfnd ..).mp hrb').2
    simp only [SimpleCtx.fT, skel_blocks, List.mem_map] at hblk
    obtain ⟨X₁, ⟨X, hX, rfl⟩, rfl⟩ := hblk
    by_cases hXb : X.id = C.b.id
    · simp only [show (X.id == C.b.id) = true by simpa using hXb, ↓reduceIte] at hrb ⊢
      simp only [H.HBlock.skel, C.b'_id] at hrb
      exact C.ssa_b hrb
    · simp only [show (X.id == C.b.id) = false by simpa using hXb, Bool.false_eq_true, ↓reduceIte] at hrb ⊢
      exact C.ssa_other hX hXb hrb
  exact ⟨C.T', by simp [hPreWith_eq, hcfg', hvalid', hssa']⟩

/-- Combined preservation theorem for `rebuild` when `s.shape ≠ .full ∨ s.cont.isSome = true`. -/
theorem rebuild_preserves_hPreWith {structs : List (String × List Ty)} {f g f' : HFunc}
    {Tf Tg : Steps.DomTree} {s : InlineSite}
    (hpf : hPreWith f.skel Tf = true) (hpg : hPreWith g.skel Tg = true)
    (hk : (s.shape != .full || s.cont.isSome || noDanglingSuccs f') = true) (hr : rebuild structs f g s = .ok f') :
    ∃ Tf', hPreWith f'.skel Tf' = true := by
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hk
  rcases hk with (hns | hcont) | hndang
  · exact simple_preserves_hPreWith hpf hpg hns hr
  · cases hsh : s.shape with
    | full =>
      unfold rebuild at hr; rw [hsh] at hr
      exact full_preserves_hPreWith hpf hpg (by simp [hcont]) hr
    | remove | splice | spliceTerm =>
      exact simple_preserves_hPreWith hpf hpg (by simp [hsh]) hr
  · cases hsh : s.shape with
    | full =>
      unfold rebuild at hr; rw [hsh] at hr
      exact full_preserves_hPreWith hpf hpg (by simp [hndang]) hr
    | remove | splice | spliceTerm =>
      exact simple_preserves_hPreWith hpf hpg (by simp [hsh]) hr

end Fe.Sonatina.Stage3.Place.Inline
