import Fe.Sonatina.Stage3.Steps.AliasGen

/-!
# Preservation of `hPreWith` across `ImmFold.mapFunc`

Proves that substituting operands via `ImmFold.mapFunc L f` preserves `hPreWith` (at the
Euler-stripped, block-restricted dominator tree `restrictReach f.skel T`) whenever `f` satisfies
`hPreWith f.skel T` and every variable alias in `L` is in scope at every use (`AliasGen.CoveredW f T L`).

This lets alias-substitution checkers (`CleanupX`, `AggAlias`, `Cae`, `BranchPruneRange`,
`SccpAlias`) verify the downstream dead-code step with `AdceH.checkFuncNoPre` instead of re-running
`hPreWith` (and `Steps.domTree`) a second or third time on `mapFuncM L f`.
-/

namespace Fe.Sonatina.Stage3.Place.MapFuncPre

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Steps
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapBlock mapFunc)
open Fe.Sonatina.Stage3.Place.AliasGen (CoveredW)

/-- Euler-stripped dominator tree whose `reach` set is restricted to the block ids of `f`. -/
def restrictReach (f : Func) (T : DomTree) : DomTree :=
  { T with
    euler := []
    reach := NatMap.ofList (f.blocks.filterMap fun b => (T.reach.find? b.id).map fun _ => (b.id, ())) }

private theorem lookup_filterMap_reach {T : DomTree} :
    ∀ {bs : List Block}, (bs.map (·.id)).Nodup → ∀ {id : Nat},
      ((bs.filterMap fun b => (T.reach.find? b.id).map fun _ => (b.id, ())).lookup id).isSome =
        (bs.any (·.id == id) && (T.reach.find? id).isSome)
  | [], _, _ => by simp
  | b :: bs, hnd, id => by
    obtain ⟨hnb, hnd'⟩ := List.nodup_cons.mp hnd
    have ih := lookup_filterMap_reach (T := T) hnd' (id := id)
    cases hrb : T.reach.find? b.id with
    | none =>
      simp only [List.filterMap_cons, hrb, Option.map_none, List.any_cons]
      by_cases heq : b.id = id
      · subst heq
        have hnot : bs.any (·.id == b.id) = false := by
          simp only [List.any_eq_false, beq_iff_eq]
          intro c hc heqc
          exact hnb (List.mem_map.mpr ⟨c, hc, heqc⟩)
        simp [ih, hnot, hrb]
      · have hbf : (b.id == id) = false := beq_false_of_ne heq
        simp [ih, hbf]
    | some _ =>
      simp only [List.filterMap_cons, hrb, Option.map_some, List.lookup_cons, List.any_cons]
      by_cases heq : b.id = id
      · subst heq; simp [hrb]
      · have hbf1 : (id == b.id) = false := beq_false_of_ne (Ne.symm heq)
        have hbf2 : (b.id == id) = false := beq_false_of_ne heq
        simp [hbf1, hbf2, ih]

private theorem restrictReach_isSome_iff {f : Func} {T : DomTree}
    (hids : (f.blocks.map (·.id)).Nodup) (id : Nat) :
    ((restrictReach f T).reach.find? id).isSome =
      (f.blocks.any (·.id == id) && (T.reach.find? id).isSome) := by
  simp only [restrictReach, NatMap.find?_ofList]
  exact lookup_filterMap_reach hids

private theorem restrictReach_isSome_of_mem {f : Func} {T : DomTree}
    (hids : (f.blocks.map (·.id)).Nodup) {blk : Block} (hb : blk ∈ f.blocks) :
    ((restrictReach f T).reach.find? blk.id).isSome = (T.reach.find? blk.id).isSome := by
  rw [restrictReach_isSome_iff hids]
  have hany : f.blocks.any (·.id == blk.id) = true := List.any_eq_true.mpr ⟨blk, hb, beq_self_eq_true _⟩
  simp [hany]

private theorem mem_of_restrictReach_isSome {f : Func} {T : DomTree}
    (hids : (f.blocks.map (·.id)).Nodup) {id : Nat}
    (h : ((restrictReach f T).reach.find? id).isSome = true) :
    (∃ blk ∈ f.blocks, blk.id = id) ∧ (T.reach.find? id).isSome = true := by
  rw [restrictReach_isSome_iff hids, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨blk, hbm, hbid⟩, hr⟩ := h
  exact ⟨⟨blk, hbm, beq_iff_eq.mp hbid⟩, hr⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l₁, l₂, hnd, hsub => by
    obtain ⟨hna, hnd₁⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ l₁, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun heq => hna (by subst heq; exact hx))).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih := nodup_length_le_of_subset hnd₁ hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem ancAux_refl (T : DomTree) (d : Nat) : ∀ fuel, T.ancAux d fuel d = true
  | 0 => by simp [DomTree.ancAux]
  | _ + 1 => by simp [DomTree.ancAux]

private theorem ancAux_step (T : DomTree) {d x p : Nat} (hi : T.idom.find? x = some p) :
    ∀ {fuel}, T.ancAux d fuel p = true → T.ancAux d (fuel + 1) x = true := by
  intro fuel h
  simp [DomTree.ancAux, hi, h]

private theorem valid_step {T : DomTree} {f : Func} (hv : T.valid f = true) {e : Block}
    (he : f.blocks.head? = some e) {blk : Block} (hb : blk ∈ f.blocks)
    (hr : (T.reach.find? blk.id).isSome = true) {p : Nat} (hi : T.idom.find? blk.id = some p) :
    (∃ blkp ∈ f.blocks, blkp.id = p) ∧ (T.reach.find? p).isSome = true ∧
      ∃ kb kp, T.post.find? blk.id = some kb ∧ T.post.find? p = some kp ∧ kb < kp := by
  have hv' := hv
  unfold DomTree.valid at hv'
  rw [he] at hv'
  dsimp only at hv'
  simp only [Bool.and_eq_true] at hv'
  have hblocks := hv'.2
  have hnone_e : T.idom.find? e.id = none := by
    have := hv'.1.1.1.2
    simpa using this
  cases hpe : T.post.find? e.id with
  | none => rw [hpe] at hblocks; cases hblocks
  | some pe =>
    rw [hpe] at hblocks
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hblocks
    rcases hblocks blk hb with hnr | ⟨hpar, _⟩
    · rw [hr] at hnr; cases hnr
    · rcases hpar with hbe | hpar
      · rw [hbe, hnone_e] at hi; cases hi
      · rw [hi] at hpar
        cases hkb : T.post.find? blk.id with
        | none => rw [hkb] at hpar; cases hpar
        | some kb =>
          rw [hkb] at hpar
          simp only [Bool.and_eq_true] at hpar
          cases hkp : T.post.find? p with
          | none => rw [hkp] at hpar; cases hpar.2
          | some kp =>
            rw [hkp] at hpar
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpar
            have hs : ∃ blkp ∈ f.blocks, blkp.id = p := by
              have hsp := hpar.1.2
              simp only [succMap, NatMap.find?_ofList] at hsp
              cases hl : (f.blocks.map fun b => (b.id, b.term.succs)).lookup p with
              | none => simp [hl] at hsp
              | some ss =>
                have hmem := mem_of_lookup hl
                obtain ⟨blkp, hbm, hbeq⟩ := List.mem_map.mp hmem
                exact ⟨blkp, hbm, congrArg Prod.fst hbeq⟩
            exact ⟨hs, hpar.1.1, kb, kp, rfl, rfl, hpar.2.1⟩

private theorem anc_chain {T : DomTree} {f : Func} (hv : T.valid f = true) {e : Block}
    (he : f.blocks.head? = some e) :
    ∀ {d x : Nat}, T.Anc d x → (∃ blk ∈ f.blocks, blk.id = x) → (T.reach.find? x).isSome = true →
      ∃ l : List Nat, l.Nodup ∧ (∀ y ∈ l, y ∈ f.blocks.map (·.id)) ∧
        (∀ y ∈ l, ∃ ky kx, T.post.find? y = some ky ∧ T.post.find? x = some kx ∧ kx ≤ ky) ∧
        (∀ fuel, l.length ≤ fuel → T.ancAux d fuel x = true) := by
  intro d x hanc
  induction hanc with
  | refl =>
    intro _ _
    exact ⟨[], List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun fuel _ => ancAux_refl T _ fuel⟩
  | @step x' p hi hrest ih =>
    intro ⟨blk, hbm, hbid⟩ hr
    subst hbid
    obtain ⟨⟨blkp, hpm, hpid⟩, hrp, kb, kp, hkb, hkp, hlt⟩ := valid_step hv he hbm hr hi
    obtain ⟨l, hnd, hsub, hpost, haux⟩ := ih ⟨blkp, hpm, hpid⟩ hrp
    have hx_not_mem : blk.id ∉ l := by
      intro hmem
      obtain ⟨ky, kxp, hky, hkx, hle⟩ := hpost blk.id hmem
      rw [hkb] at hky; cases hky
      rw [hkp] at hkx; cases hkx
      omega
    refine ⟨blk.id :: l, List.nodup_cons.mpr ⟨hx_not_mem, hnd⟩, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_map_of_mem hbm
      · exact hsub y hy
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨kb, kb, hkb, hkb, Nat.le_refl _⟩
      · obtain ⟨ky, kxp, hky, hkx, hle⟩ := hpost y hy
        rw [hkp] at hkx; cases hkx
        exact ⟨ky, kb, hky, hkb, by omega⟩
    · intro fuel hlen
      cases fuel with
      | zero => simp at hlen
      | succ fuel' => exact ancAux_step T hi (haux fuel' (by simpa using hlen))

/-- Completeness of `DomTree.anc` for any reachable block of a validated dominator tree `T`. -/
theorem anc_complete {T : DomTree} {f : Func} (hv : T.valid f = true) {blk : Block}
    (hb : blk ∈ f.blocks) (hr : (T.reach.find? blk.id).isSome = true) {d : Nat}
    (hanc : T.Anc d blk.id) : T.anc d blk.id = true := by
  have he_ex : ∃ e, f.blocks.head? = some e := by
    cases hh : f.blocks.head? with
    | none => unfold DomTree.valid at hv; rw [hh] at hv; cases hv
    | some e => exact ⟨e, rfl⟩
  obtain ⟨e, he⟩ := he_ex
  have hsize : f.blocks.length ≤ T.size := by
    unfold DomTree.valid at hv
    rw [he] at hv
    dsimp only at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.2
  obtain ⟨l, hnd, hsub, _, haux⟩ := anc_chain hv he hanc ⟨blk, hb, rfl⟩ hr
  have hlen : l.length ≤ T.size := by
    have h1 := nodup_length_le_of_subset hnd hsub
    rw [List.length_map] at h1
    omega
  exact haux T.size hlen

private theorem cfgOk_ids {f : Func} (hcfg : f.cfgOk = true) : (f.blocks.map (·.id)).Nodup := by
  unfold Func.cfgOk at hcfg
  cases hh : f.blocks.head? with
  | none => rw [hh] at hcfg; cases hcfg
  | some e =>
    rw [hh] at hcfg
    simp only [Bool.and_eq_true] at hcfg
    exact distinct_nodup hcfg.1.2

private theorem mem_of_ofListBy_isSome {α : Type} (key : α → Nat) :
    ∀ {l : List α} {k : Nat}, ((NatMap.ofListBy key l).find? k).isSome = true → ∃ a ∈ l, key a = k
  | [], _, h => by simp [NatMap.ofListBy] at h
  | a :: l, k, h => by
    simp only [NatMap.ofListBy, List.foldr_cons, NatMap.find?_insert] at h
    by_cases heq : k = key a
    · exact ⟨a, List.mem_cons_self .., heq.symm⟩
    · simp only [heq, ↓reduceIte] at h
      obtain ⟨b, hb, hkb⟩ := mem_of_ofListBy_isSome key h
      exact ⟨b, List.mem_cons_of_mem _ hb, hkb⟩

private theorem cfgOk_succ_mem {f : Func} (hcfg : f.cfgOk = true) {blk : Block}
    (hb : blk ∈ f.blocks) {s : Nat} (hs : s ∈ blk.term.succs) :
    ∃ bs ∈ f.blocks, bs.id = s := by
  unfold Func.cfgOk at hcfg
  cases hh : f.blocks.head? with
  | none => rw [hh] at hcfg; cases hcfg
  | some e =>
    rw [hh] at hcfg
    simp only [Bool.and_eq_true, List.all_eq_true] at hcfg
    have hbl := (hcfg.2 blk hb).1 s hs
    exact mem_of_ofListBy_isSome (fun b : Block => b.id) hbl.2

private theorem lookup_eq_some_of_mem_nodup {α : Type} :
    ∀ {l : List (Nat × α)}, (l.map (·.1)).Nodup → ∀ {k : Nat} {v : α}, (k, v) ∈ l → l.lookup k = some v
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (k', v') :: rest, hnd, k, v, hmem => by
    obtain ⟨hnk, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.lookup_cons]
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq; simp
    · have hne : k ≠ k' := fun h => hnk (List.mem_map.mpr ⟨(k, v), hrest, h⟩)
      simp [beq_false_of_ne hne]
      exact lookup_eq_some_of_mem_nodup hnd' hrest

private theorem find?_block_of_mem_nodup :
    ∀ {bs : List HBlock}, (bs.map (·.id)).Nodup → ∀ {blk : HBlock},
      blk ∈ bs → bs.find? (·.id == blk.id) = some blk
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: bs, hids, blk, hb => by
    obtain ⟨hnb, hnd'⟩ := List.nodup_cons.mp hids
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hb with rfl | hrest
    · simp
    · have hne : b.id ≠ blk.id := fun h => hnb (List.mem_map.mpr ⟨blk, hrest, h.symm⟩)
      simp [beq_false_of_ne hne]
      exact find?_block_of_mem_nodup hnd' hrest

private theorem hblock?_of_mem_nodup {f : HFunc} (hids : (f.blocks.map (·.id)).Nodup) {blk : HBlock}
    (hb : blk ∈ f.blocks) : f.block? blk.id = some blk :=
  find?_block_of_mem_nodup hids hb

private theorem succsOf_mem_of_nodup {f : Func} (hids : (f.blocks.map (·.id)).Nodup) {blk : Block}
    (hb : blk ∈ f.blocks) : succsOf (succMap f) blk.id = blk.term.succs := by
  unfold succsOf succMap
  rw [NatMap.find?_ofList]
  have hnd : ((f.blocks.map fun b => (b.id, b.term.succs)).map (·.1)).Nodup := by
    simpa [List.map_map, Function.comp_def] using hids
  have hmem : (blk.id, blk.term.succs) ∈ f.blocks.map fun b => (b.id, b.term.succs) :=
    List.mem_map.mpr ⟨blk, hb, rfl⟩
  rw [lookup_eq_some_of_mem_nodup hnd hmem]
  rfl

private theorem ancAux_restrictReach (f : Func) (T : DomTree) (d : Nat) :
    ∀ fuel b, (restrictReach f T).ancAux d fuel b = T.ancAux d fuel b
  | 0, _ => rfl
  | fuel + 1, b => by
    unfold DomTree.ancAux
    have hid : (restrictReach f T).idom = T.idom := rfl
    rw [hid]
    cases T.idom.find? b with
    | none => rfl
    | some p => simp [ancAux_restrictReach f T d fuel p]

private theorem ancE_restrictReach (f : Func) (T : DomTree) (d b : Nat) :
    (restrictReach f T).ancE d b = T.anc d b := by
  unfold DomTree.ancE DomTree.anc
  have he : (restrictReach f T).euler = [] := rfl
  have hs : (restrictReach f T).size = T.size := rfl
  rw [he, hs]
  exact ancAux_restrictReach f T d T.size b

private theorem valid_restrictReach {T : DomTree} {f : Func}
    (hcfg : f.cfgOk = true) (hv : T.valid f = true) :
    (restrictReach f T).valid f = true := by
  have hids : (f.blocks.map (·.id)).Nodup := cfgOk_ids hcfg
  have hv' := hv
  unfold DomTree.valid at hv' ⊢
  cases hh : f.blocks.head? with
  | none => rw [hh] at hv'; cases hv'
  | some e =>
    rw [hh] at hv'
    have hem : e ∈ f.blocks := List.mem_of_head? hh
    dsimp only at hv' ⊢
    simp only [Bool.and_eq_true] at hv' ⊢
    have heul : (restrictReach f T).eulerCheck = true := by simp [restrictReach, DomTree.eulerCheck]
    have hre : ((restrictReach f T).reach.find? e.id).isSome = true := by
      rw [restrictReach_isSome_of_mem hids hem]; exact hv'.1.1.1.1
    refine ⟨⟨⟨⟨hre, hv'.1.1.1.2⟩, hv'.1.1.2⟩, heul⟩, ?_⟩
    have hblks := hv'.2
    cases hpe : T.post.find? e.id with
    | none => rw [hpe] at hblks; cases hblks
    | some pe =>
      rw [hpe] at hblks
      rw [show (restrictReach f T).post = T.post from rfl, hpe]
      dsimp only at hblks ⊢
      rw [List.all_eq_true] at hblks ⊢
      intro blk hbm
      have hblk := hblks blk hbm
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.all_eq_true] at hblk ⊢
      rw [restrictReach_isSome_of_mem hids hbm]
      by_cases hrb : (T.reach.find? blk.id).isSome = true
      · rcases hblk with hnr | ⟨hpar, hedges⟩
        · rw [hrb] at hnr; cases hnr
        · right
          refine ⟨?_, fun s hs => ?_⟩
          · rcases hpar with hbe | hpar
            · exact Or.inl hbe
            · right
              rw [show (restrictReach f T).idom = T.idom from rfl]
              cases hid : T.idom.find? blk.id with
              | none => rw [hid] at hpar; cases hpar
              | some d =>
                cases hkb : T.post.find? blk.id with
                | none => rw [hid, hkb] at hpar; cases hpar
                | some kb =>
                  rw [hid, hkb] at hpar
                  simp only [Bool.and_eq_true] at hpar ⊢
                  have hd_mem : ∃ blkd ∈ f.blocks, blkd.id = d := by
                    have hsp := hpar.1.2
                    simp only [succMap, NatMap.find?_ofList] at hsp
                    cases hl : (f.blocks.map fun b => (b.id, b.term.succs)).lookup d with
                    | none => simp [hl] at hsp
                    | some ss =>
                      obtain ⟨blkd, hdm, hbeq⟩ := List.mem_map.mp (mem_of_lookup hl)
                      exact ⟨blkd, hdm, congrArg Prod.fst hbeq⟩
                  obtain ⟨blkd, hdm, hdid⟩ := hd_mem
                  have hrd : ((restrictReach f T).reach.find? d).isSome = true := by
                    rw [← hdid, restrictReach_isSome_of_mem hids hdm, hdid]; exact hpar.1.1
                  exact ⟨⟨hrd, hpar.1.2⟩, hpar.2⟩
          · have hed := hedges s hs
            have hs' : s ∈ blk.term.succs := by rwa [succsOf_mem_of_nodup hids hbm] at hs
            obtain ⟨bs, hbs, hsid⟩ := cfgOk_succ_mem hcfg hbm hs'
            have hrs : ((restrictReach f T).reach.find? s).isSome = true := by
              rw [← hsid, restrictReach_isSome_of_mem hids hbs, hsid]; exact hed.1
            refine ⟨hrs, ?_⟩
            rcases hed.2 with hse | hdoms
            · exact Or.inl hse
            · right
              rw [show (restrictReach f T).idom = T.idom from rfl]
              cases hid : T.idom.find? s with
              | none => rw [hid] at hdoms; cases hdoms
              | some d =>
                rw [hid] at hdoms
                simp only [Bool.or_eq_true] at hdoms ⊢
                rcases hdoms with hde | hance
                · exact Or.inl hde
                · right
                  have hanc := DomTree.ancE_sound hv hance
                  rw [ancE_restrictReach]
                  exact anc_complete hv hbm hrb hanc
      · exact Or.inl (by cases h : T.reach.find? blk.id <;> simp_all)

private theorem defsOf_find?_param {f : Func} (hu : UniqueDefs f) {x : Nat}
    (hx : x ∈ f.params.map (·.1)) : (Steps.defsOf f).find? x = some .param := by
  have hdl : (x, Steps.Def.param) ∈ Steps.defList f := by
    unfold Steps.defList
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rw [Steps.defsOf, NatMap.find?_ofList]
  exact lookup_eq_some_of_mem_nodup hu hdl

private theorem defsOf_find?_phi {f : Func} (hu : UniqueDefs f) {blk : Block}
    (hb : blk ∈ f.blocks) {x : Nat} (hx : x ∈ blk.phis.map (·.dst)) :
    (Steps.defsOf f).find? x = some (.phi blk.id) := by
  have hdl : (x, Steps.Def.phi blk.id) ∈ Steps.defList f := by
    unfold Steps.defList
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨blk, hb,
      List.mem_append_left _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)⟩)
  rw [Steps.defsOf, NatMap.find?_ofList]
  exact lookup_eq_some_of_mem_nodup hu hdl

private theorem defsOf_find?_stmt {f : Func} (hu : UniqueDefs f) {blk : Block}
    (hb : blk ∈ f.blocks) {j : Nat} {s : Stmt} (hs : blk.body[j]? = some s)
    {x : Nat} (hx : x ∈ s.dsts.map (·.1)) :
    (Steps.defsOf f).find? x = some (.stmt blk.id j) := by
  have hdl : (x, Steps.Def.stmt blk.id j) ∈ Steps.defList f := by
    unfold Steps.defList
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hmem : (s, j) ∈ blk.body.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using hs)
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨blk, hb,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨(s, j), hmem,
        List.mem_map.mpr ⟨p, hp, rfl⟩⟩)⟩)
  rw [Steps.defsOf, NatMap.find?_ofList]
  exact lookup_eq_some_of_mem_nodup hu hdl

private theorem useOk_of_domAt {f : Func} {T : DomTree}
    (hv : T.valid f = true) (hu : UniqueDefs f)
    {b k x : Nat} {blk : Block} (hb : blk ∈ f.blocks) (hbid : blk.id = b)
    (hr : (T.reach.find? b).isSome = true)
    (hdom : DomAt f T b k x) : useOk (Steps.defsOf f) T b k (.var x) = true := by
  subst hbid
  rcases hdom with hp | ⟨blk', hb', hphi | ⟨j, hjk, s, hs, hx⟩⟩ | ⟨d, hne, hanc, blk', hb', hphi | ⟨s, hs, hx⟩⟩
  · simp [useOk, defsOf_find?_param hu hp]
  · have hbm' := List.mem_of_find?_eq_some hb'
    have hbid' : blk'.id = blk.id := by simpa using List.find?_some hb'
    simp [useOk, defsOf_find?_phi hu hbm' hphi, hbid']
  · have hbm' := List.mem_of_find?_eq_some hb'
    have hbid' : blk'.id = blk.id := by simpa using List.find?_some hb'
    simp [useOk, defsOf_find?_stmt hu hbm' hs hx, hbid', hjk]
  · have hbm' := List.mem_of_find?_eq_some hb'
    have hbid' : blk'.id = d := by simpa using List.find?_some hb'
    have ha := anc_complete hv hb hr hanc
    simp [useOk, defsOf_find?_phi hu hbm' hphi, hbid', hne, ha]
  · have hbm' := List.mem_of_find?_eq_some hb'
    have hbid' : blk'.id = d := by simpa using List.find?_some hb'
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
    have ha := anc_complete hv hb hr hanc
    simp [useOk, defsOf_find?_stmt hu hbm' hj hx, hbid', hne, ha]

private theorem phiUseOk_of_domAt {f : Func} {T : DomTree}
    (hv : T.valid f = true) (hu : UniqueDefs f)
    {p x : Nat} {pblk : Block} (hp : pblk ∈ f.blocks) (hpid : pblk.id = p)
    (hr : (T.reach.find? p).isSome = true)
    (hdom : DomAt f T p pblk.body.length x) : phiUseOk (Steps.defsOf f) T p (.var x) = true := by
  subst hpid
  rcases hdom with hpar | ⟨blk', hb', hphi | ⟨j, _, s, hs, hx⟩⟩ | ⟨d, _, hanc, blk', hb', hphi | ⟨s, hs, hx⟩⟩
  · simp [phiUseOk, defsOf_find?_param hu hpar]
  · have hbm' := List.mem_of_find?_eq_some hb'
    have hbid' : blk'.id = pblk.id := by simpa using List.find?_some hb'
    simp [phiUseOk, defsOf_find?_phi hu hbm' hphi, hbid', DomTree.anc, ancAux_refl]
  · have hbm' := List.mem_of_find?_eq_some hb'
    have hbid' : blk'.id = pblk.id := by simpa using List.find?_some hb'
    simp [phiUseOk, defsOf_find?_stmt hu hbm' hs hx, hbid', DomTree.anc, ancAux_refl]
  · have hbm' := List.mem_of_find?_eq_some hb'
    have hbid' : blk'.id = d := by simpa using List.find?_some hb'
    have ha := anc_complete hv hp hr hanc
    simp [phiUseOk, defsOf_find?_phi hu hbm' hphi, hbid', ha]
  · have hbm' := List.mem_of_find?_eq_some hb'
    have hbid' : blk'.id = d := by simpa using List.find?_some hb'
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
    have ha := anc_complete hv hp hr hanc
    simp [phiUseOk, defsOf_find?_stmt hu hbm' hj hx, hbid', ha]

private theorem inst_skel_args_mapOps (g : Operand → Operand) (i : HInst) :
    (i.mapOps g).skel.args = i.ops.map g := by
  have hfm : ∀ args : List AggArg,
      (args.map (AggArg.mapOp g)).filterMap AggArg.operand? = (args.filterMap AggArg.operand?).map g := by
    intro args
    induction args with
    | nil => rfl
    | cons a as ih =>
      cases a with
      | op o => simp [AggArg.mapOp, AggArg.operand?, List.filterMap, ih]
      | zero ty => simp [AggArg.mapOp, AggArg.operand?, List.filterMap, ih]
  cases i with
  | base bi =>
    cases bi <;> simp [HInst.mapOps, Inst.mapOps, HInst.skel, HInst.ops, Inst.args]
  | aggMake _ args | enumMake _ _ args =>
    simp [HInst.mapOps, HInst.skel, HInst.ops, Inst.args, hfm]
  | _ => simp [HInst.mapOps, HInst.skel, HInst.ops, Inst.args]

private theorem term_skel_args_mapOps (g : Operand → Operand) (t : HTerm) :
    (t.mapOps g).skel.args = t.ops.map g := by
  cases t with
  | base bt =>
    cases bt <;> simp [HTerm.mapOps, Term.mapOps, HTerm.skel, HTerm.ops, Term.args, List.map_map]
  | _ => simp [HTerm.mapOps, HTerm.skel, HTerm.ops, Term.args]

private theorem mapFunc_skel_defList (L : List (Nat × Operand)) (f : HFunc) :
    Steps.defList (mapFunc L f).skel = Steps.defList f.skel := by
  unfold Steps.defList HFunc.skel mapFunc
  congr 1
  simp only [List.map_map, List.flatMap_map]
  apply List.flatMap_congr
  intro b _
  simp only [Function.comp_apply, mapBlock, List.map_map]
  congr 1
  rw [List.zipIdx_map, List.zipIdx_map, List.flatMap_map, List.flatMap_map]
  apply List.flatMap_congr
  intro p _
  rfl

private theorem mapFunc_skel_defsOf (L : List (Nat × Operand)) (f : HFunc) :
    Steps.defsOf (mapFunc L f).skel = Steps.defsOf f.skel := by
  simp only [Steps.defsOf, mapFunc_skel_defList]

private theorem mapFunc_skel_predMap (L : List (Nat × Operand)) (f : HFunc) :
    predMap (mapFunc L f).skel = predMap f.skel := by
  unfold predMap HFunc.skel mapFunc
  simp only [List.map_map, List.foldl_map]
  congr 1
  funext m b
  simp only [Function.comp_apply, mapBlock, HTerm.skel_succs_mapOps]

private theorem mapFunc_skel_ofListBy_isSome (L : List (Nat × Operand)) (f : HFunc) (t : Nat) :
    ((NatMap.ofListBy (·.id) (mapFunc L f).skel.blocks).find? t).isSome =
      ((NatMap.ofListBy (·.id) f.skel.blocks).find? t).isSome := by
  simp only [NatMap.ofListBy, HFunc.skel, mapFunc, List.map_map]
  induction f.blocks with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, Function.comp_apply, mapBlock, List.foldr_cons, NatMap.find?_insert]
    by_cases h : t = b.id
    · simp [h]
    · simp [h, ih]

private theorem mapFunc_skel_cfgOk (L : List (Nat × Operand)) (f : HFunc) :
    (mapFunc L f).skel.cfgOk = f.skel.cfgOk := by
  unfold Func.cfgOk
  have hids : ((mapFunc L f).skel.blocks.map (·.id)) = (f.skel.blocks.map (·.id)) := by
    simp only [HFunc.skel, mapFunc, List.map_map]
    apply List.map_congr_left; intro b _; rfl
  rw [hids, mapFunc_skel_predMap]
  cases hf : f.blocks with
  | nil => simp [HFunc.skel, mapFunc, hf]
  | cons e bs =>
    have hof : ∀ t, ((NatMap.ofListBy (·.id) ((mapFunc L f).skel.blocks)).find? t).isSome =
        ((NatMap.ofListBy (·.id) f.skel.blocks).find? t).isSome :=
      mapFunc_skel_ofListBy_isSome L f
    have hhead1 : (mapFunc L f).skel.blocks.head? = some (mapBlock L e).skel := by
      simp [HFunc.skel, mapFunc, hf, HBlock.skel]
    have hhead2 : f.skel.blocks.head? = some e.skel := by
      simp [HFunc.skel, hf, HBlock.skel]
    rw [hhead1, hhead2]
    dsimp only
    congr 1
    · congr 1
      simp only [HBlock.skel, mapBlock, List.isEmpty_map]
    · have hblks1 : (mapFunc L f).skel.blocks = f.blocks.map (fun b => (mapBlock L b).skel) := by
        simp [HFunc.skel, mapFunc, HBlock.skel, List.map_map, Function.comp_def]
      have hblks2 : f.skel.blocks = f.blocks.map HBlock.skel := rfl
      conv_lhs => rw [hblks1, List.all_map]
      conv_rhs => rw [hblks2, List.all_map]
      congr 1; funext b
      simp only [Function.comp_apply, HBlock.skel, mapBlock, HTerm.skel_succs_mapOps]
      congr 1
      · congr 1; funext t; congr 1; simpa [hblks1, hblks2, HBlock.skel, mapBlock] using hof t
      · rw [List.all_map]
        congr 1; funext φ
        have hins : (H.mapPhi (aliasOp L) φ).incoming.map (·.2) = φ.incoming.map (·.2) := by
          simp [H.mapPhi, List.map_map]
        simp only [Function.comp_apply, hins]

private theorem mapFunc_skel_valid (L : List (Nat × Operand)) (f : HFunc) (T : DomTree) :
    T.valid (mapFunc L f).skel = T.valid f.skel := by
  have hsm : succMap (mapFunc L f).skel = succMap f.skel := by
    unfold succMap HFunc.skel mapFunc
    congr 1
    simp only [List.map_map]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply, mapBlock, HTerm.skel_succs_mapOps]
  unfold DomTree.valid
  rw [hsm]
  simp only [HFunc.skel, mapFunc, List.map_map, List.length_map]
  cases f.blocks with
  | nil => rfl
  | cons e bs =>
    simp only [List.head?_cons, List.map_cons, Function.comp_apply, mapBlock]
    cases T.post.find? e.id with
    | none => rfl
    | some pe =>
      simp only [List.all_cons, List.all_map]
      rfl

private theorem useOk_of_useOkE {D : NatMap Def} {T : DomTree} {f : Func}
    (hv : T.valid f = true) {blk : Block} (hb : blk ∈ f.blocks)
    (hr : (T.reach.find? blk.id).isSome = true) {k : Nat} {o : Operand}
    (h : useOkE D T blk.id k o = true) : useOk D T blk.id k o = true := by
  cases o with
  | imm _ _ => rfl
  | var v =>
    unfold useOkE at h
    unfold useOk
    dsimp only at h ⊢
    cases hd : D.find? v with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      cases d with
      | param => rfl
      | phi d' =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
        rcases h with heq | ⟨hne, hance⟩
        · exact Or.inl heq
        · exact Or.inr ⟨hne, anc_complete hv hb hr (DomTree.ancE_sound hv hance)⟩
      | stmt d' j =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
        rcases h with heq | ⟨hne, hance⟩
        · exact Or.inl heq
        · exact Or.inr ⟨hne, anc_complete hv hb hr (DomTree.ancE_sound hv hance)⟩

private theorem phiUseOk_of_phiUseOkE {D : NatMap Def} {T : DomTree} {f : Func}
    (hv : T.valid f = true) {pblk : Block} (hp : pblk ∈ f.blocks)
    (hr : (T.reach.find? pblk.id).isSome = true) {o : Operand}
    (h : phiUseOkE D T pblk.id o = true) : phiUseOk D T pblk.id o = true := by
  cases o with
  | imm _ _ => rfl
  | var v =>
    unfold phiUseOkE at h
    unfold phiUseOk
    dsimp only at h ⊢
    cases hd : D.find? v with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      cases d with
      | param => rfl
      | phi d' => exact anc_complete hv hp hr (DomTree.ancE_sound hv h)
      | stmt d' j => exact anc_complete hv hp hr (DomTree.ancE_sound hv h)

/-- `ImmFold.mapFunc L f` satisfies `hPreWith` at `restrictReach f.skel T` whenever `f` satisfies
    `hPreWith f.skel T = true` and every variable alias in `L` is in scope at every use
    (`AliasGen.CoveredW f T L`). -/
theorem hPreWith_mapFunc {f : HFunc} {T : DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel T = true) (hCov : CoveredW f T L) :
    hPreWith (mapFunc L f).skel (restrictReach f.skel T) = true := by
  set T₀ : DomTree := restrictReach f.skel T
  have hcfg : f.skel.cfgOk = true := hPreWith_cfgOk hP
  have hv : T.valid f.skel = true := hPreWith_valid hP
  have hssa : ssa f.skel T = true := hPreWith_ssa hP
  have hu : UniqueDefs f.skel := UniqueDefs.of_ssa hssa
  have hids_sk : (f.skel.blocks.map (·.id)).Nodup := DefinedH.hPreWith_ids hP
  have hids : (f.blocks.map (·.id)).Nodup := by simpa [HFunc.skel, List.map_map, Function.comp_def] using hids_sk
  have hcfg' : (mapFunc L f).skel.cfgOk = true := by rw [mapFunc_skel_cfgOk]; exact hcfg
  have hv' : T₀.valid (mapFunc L f).skel = true := by
    rw [mapFunc_skel_valid]; exact valid_restrictReach hcfg hv
  suffices hssa' : ssa (mapFunc L f).skel T₀ = true by
    simp [hPreWith, hcfg', hv', hssa']
  unfold ssa at hssa ⊢
  simp only [Bool.and_eq_true] at hssa ⊢
  obtain ⟨⟨hdist, _⟩, hblks⟩ := hssa
  rw [mapFunc_skel_defList, mapFunc_skel_defsOf]
  have heul₀ : T₀.eulerCheck = true := by simp [T₀, restrictReach, DomTree.eulerCheck]
  refine ⟨⟨hdist, heul₀⟩, ?_⟩
  have huseE₀ : ∀ b k o, useOkE (Steps.defsOf f.skel) T₀ b k o = useOk (Steps.defsOf f.skel) T b k o := by
    intro b k o
    cases o with
    | imm _ _ => rfl
    | var v =>
      simp only [useOkE, useOk]
      cases (Steps.defsOf f.skel).find? v with
      | none => rfl
      | some d => cases d <;> simp [T₀, ancE_restrictReach]
  have hphiE₀ : ∀ p o, phiUseOkE (Steps.defsOf f.skel) T₀ p o = phiUseOk (Steps.defsOf f.skel) T p o := by
    intro p o
    cases o with
    | imm _ _ => rfl
    | var v =>
      simp only [phiUseOkE, phiUseOk]
      cases (Steps.defsOf f.skel).find? v with
      | none => rfl
      | some d => cases d <;> simp [T₀, ancE_restrictReach]
  rw [List.all_eq_true] at hblks ⊢
  intro b' hb'
  simp only [HFunc.skel, mapFunc, List.map_map, List.mem_map] at hb'
  obtain ⟨blk, hbm, rfl⟩ := hb'
  have hsk_mem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem hbm
  have hblk_ssa := hblks blk.skel hsk_mem
  by_cases hrb : (T.reach.find? blk.id).isSome = true
  · have hrb₀ : (T₀.reach.find? blk.id).isSome = true := by
      simpa [T₀, HBlock.skel] using (restrictReach_isSome_of_mem hids_sk hsk_mem).trans hrb
    have hnr : (T.reach.find? blk.id).isNone = false := by cases h : T.reach.find? blk.id <;> simp_all
    have hnr₀ : (T₀.reach.find? blk.id).isNone = false := by cases h : T₀.reach.find? blk.id <;> simp_all
    simp only [Function.comp_apply, mapBlock, HBlock.skel] at hblk_ssa ⊢
    simp only [hnr, hnr₀, Bool.false_or, Bool.and_eq_true] at hblk_ssa ⊢
    obtain ⟨⟨hphis, hbody⟩, hterm⟩ := hblk_ssa
    have hfb : f.block? blk.id = some blk := hblock?_of_mem_nodup hids hbm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- phis
      rw [List.all_eq_true] at hphis ⊢
      intro φ' hφ'
      simp only [List.mem_map] at hφ'
      obtain ⟨φ, hφm, rfl⟩ := hφ'
      have hφ_ok := hphis φ hφm
      rw [List.all_eq_true] at hφ_ok ⊢
      intro q' hq'
      simp only [H.mapPhi, List.mem_map] at hq'
      obtain ⟨q, hqm, rfl⟩ := hq'
      have hq_ok := hφ_ok q hqm
      by_cases hrq₀ : (T₀.reach.find? q.2).isSome = true
      · obtain ⟨⟨pblk_sk, hpbm_sk, hpid⟩, hrq⟩ := mem_of_restrictReach_isSome hids_sk hrq₀
        have hnrq : (T.reach.find? q.2).isNone = false := by cases h : T.reach.find? q.2 <;> simp_all
        have hnrq₀ : (T₀.reach.find? q.2).isNone = false := by cases h : T₀.reach.find? q.2 <;> simp_all
        simp only [hnrq, hnrq₀, Bool.false_or] at hq_ok ⊢
        rw [hphiE₀]
        cases hq1 : q.1 with
        | imm _ _ => rfl
        | var v =>
          rw [hq1] at hq_ok
          simp only [aliasOp]
          cases hlk : L.lookup v with
          | none =>
            exact hpid ▸ phiUseOk_of_phiUseOkE hv hpbm_sk (hpid ▸ hrq) (hpid ▸ hq_ok)
          | some o =>
            cases o with
            | imm _ _ => rfl
            | var x =>
              simp only [HFunc.skel, List.mem_map] at hpbm_sk
              obtain ⟨pblk, hpbm, rfl⟩ := hpbm_sk
              have hpfb : f.block? q.2 = some pblk := by
                rw [← hpid]; exact hblock?_of_mem_nodup hids hpbm
              have hdom := (hCov v x hlk blk.id blk hfb hrb).2.2 φ hφm q hqm hq1 pblk hpfb hrq
              exact phiUseOk_of_domAt hv hu (List.mem_map_of_mem hpbm) hpid hrq (by simpa [HBlock.skel] using hdom)
      · exact Bool.or_eq_true_iff.mpr (Or.inl (by cases h : T₀.reach.find? q.2 <;> simp_all))
    · -- body
      rw [List.all_eq_true] at hbody ⊢
      intro sk' hsk'
      rw [List.zipIdx_map, List.zipIdx_map, List.mem_map] at hsk'
      obtain ⟨⟨s', k⟩, hskm', rfl⟩ := hsk'
      rw [List.mem_map] at hskm'
      obtain ⟨⟨s, k'⟩, hskm, heq⟩ := hskm'
      simp only [Prod.map, id_eq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hget : blk.body[k']? = some s := by
        have := List.mem_zipIdx_iff_getElem?.mp hskm
        simpa using this
      have hs_ok := hbody (⟨s.dsts, s.inst.skel⟩, k') (by
        rw [List.zipIdx_map]
        exact List.mem_map.mpr ⟨(s, k'), hskm, rfl⟩)
      rw [List.all_eq_true] at hs_ok ⊢
      intro o' ho'
      rw [huseE₀]
      have ho_map : o' ∈ s.inst.ops.map (aliasOp L) := by
        simpa [HStmt.mapOps, inst_skel_args_mapOps] using ho'
      obtain ⟨o, hom, rfl⟩ := List.mem_map.mp ho_map
      have ho_ok := hs_ok o (by
        show o ∈ s.inst.args
        rw [← MemLeg.HInst.ops_eq_args]; exact hom)
      cases o with
      | imm _ _ => rfl
      | var v =>
        simp only [aliasOp]
        cases hlk : L.lookup v with
        | none => exact useOk_of_useOkE hv hsk_mem hrb ho_ok
        | some t =>
          cases t with
          | imm _ _ => rfl
          | var x =>
            have hdom := (hCov v x hlk blk.id blk hfb hrb).1 k' s hget hom
            exact useOk_of_domAt hv hu hsk_mem rfl hrb hdom
    · -- term
      rw [List.all_eq_true] at hterm ⊢
      intro o' ho'
      rw [huseE₀]
      have ho_map : o' ∈ blk.term.ops.map (aliasOp L) := by
        simpa [term_skel_args_mapOps] using ho'
      obtain ⟨o, hom, rfl⟩ := List.mem_map.mp ho_map
      have ho_ok := hterm o (by
        show o ∈ blk.term.args
        rw [← MemLeg.HTerm.ops_eq_args]; exact hom)
      have hlen : (blk.body.map (HStmt.mapOps (aliasOp L))).length = blk.body.length := List.length_map ..
      rw [List.length_map, hlen]
      cases o with
      | imm _ _ => rfl
      | var v =>
        simp only [aliasOp]
        cases hlk : L.lookup v with
        | none => exact useOk_of_useOkE hv hsk_mem hrb (by simpa [HBlock.skel, List.length_map] using ho_ok)
        | some t =>
          cases t with
          | imm _ _ => rfl
          | var x =>
            have hdom := (hCov v x hlk blk.id blk hfb hrb).2.1 hom
            exact useOk_of_domAt hv hu hsk_mem rfl hrb hdom
  · have hnr₀ : (T₀.reach.find? blk.id).isNone = true := by
      have h1 := restrictReach_isSome_of_mem (T := T) hids_sk hsk_mem
      cases h : T₀.reach.find? blk.id with
      | none => rfl
      | some _ => simp [T₀, HBlock.skel, h] at h1; exact absurd h1 hrb
    simp [Function.comp_apply, mapBlock, hnr₀]

/-- Substituting variables with earlier statements in the exact same block (e.g. `Cae` twins at `k`
    for `k + 1`) preserves `hPreWith` at the exact same dominator tree `T` (including Euler tour). -/
theorem hPreWith_mapFunc_sameBlock {f : HFunc} {T : DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel T = true)
    (hL : ∀ v o, L.lookup v = some o →
      match o with
      | .imm _ _ => True
      | .var v' => ∃ d j, (Steps.defsOf f.skel).find? v = some (.stmt d (j + 1)) ∧
          (Steps.defsOf f.skel).find? v' = some (.stmt d j)) :
    hPreWith (mapFunc L f).skel T = true := by
  have hcfg : f.skel.cfgOk = true := hPreWith_cfgOk hP
  have hv : T.valid f.skel = true := hPreWith_valid hP
  have hssa : ssa f.skel T = true := hPreWith_ssa hP
  have hcfg' : (mapFunc L f).skel.cfgOk = true := by rw [mapFunc_skel_cfgOk]; exact hcfg
  have hv' : T.valid (mapFunc L f).skel = true := by rw [mapFunc_skel_valid]; exact hv
  suffices hssa' : ssa (mapFunc L f).skel T = true by simp [hPreWith, hcfg', hv', hssa']
  unfold ssa at hssa ⊢
  simp only [Bool.and_eq_true] at hssa ⊢
  obtain ⟨⟨hdist, heul⟩, hblks⟩ := hssa
  rw [mapFunc_skel_defList, mapFunc_skel_defsOf]
  refine ⟨⟨hdist, heul⟩, ?_⟩
  have huse_step : ∀ b k o, useOkE (Steps.defsOf f.skel) T b k o = true →
      useOkE (Steps.defsOf f.skel) T b k (aliasOp L o) = true := by
    intro b k o ho
    cases o with
    | imm _ _ => exact ho
    | var v =>
      simp only [aliasOp]
      cases hlk : L.lookup v with
      | none => exact ho
      | some t =>
        cases t with
        | imm _ _ => rfl
        | var v' =>
          obtain ⟨d, j, hdv, hdv'⟩ := hL v (.var v') hlk
          simp only [useOkE, hdv] at ho
          simp only [Option.getD_some, useOkE, hdv']
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ho ⊢
          rcases ho with ⟨hdb, hlt⟩ | hanc
          · exact Or.inl ⟨hdb, by omega⟩
          · exact Or.inr hanc
  have hphi_step : ∀ p o, phiUseOkE (Steps.defsOf f.skel) T p o = true →
      phiUseOkE (Steps.defsOf f.skel) T p (aliasOp L o) = true := by
    intro p o ho
    cases o with
    | imm _ _ => exact ho
    | var v =>
      simp only [aliasOp]
      cases hlk : L.lookup v with
      | none => exact ho
      | some t =>
        cases t with
        | imm _ _ => rfl
        | var v' =>
          obtain ⟨d, j, hdv, hdv'⟩ := hL v (.var v') hlk
          simp only [phiUseOkE, hdv] at ho
          simp only [Option.getD_some, phiUseOkE, hdv']
          exact ho
  rw [List.all_eq_true] at hblks ⊢
  intro b' hb'
  simp only [HFunc.skel, mapFunc, List.map_map, List.mem_map] at hb'
  obtain ⟨blk, hbm, rfl⟩ := hb'
  have hblk_ssa := hblks blk.skel (List.mem_map_of_mem hbm)
  simp only [Function.comp_apply, mapBlock, HBlock.skel, Bool.or_eq_true, Bool.and_eq_true] at hblk_ssa ⊢
  rcases hblk_ssa with hnr | ⟨⟨hphis, hbody⟩, hterm⟩
  · exact Or.inl hnr
  · right
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.all_eq_true] at hphis ⊢
      intro φ' hφ'
      obtain ⟨φ, hφm, rfl⟩ := List.mem_map.mp hφ'
      have hφ_ok := hphis φ hφm
      rw [List.all_eq_true] at hφ_ok ⊢
      intro q' hq'
      simp only [H.mapPhi, List.mem_map] at hq'
      obtain ⟨q, hqm, rfl⟩ := hq'
      have hq_ok := hφ_ok q hqm
      simp only [Bool.or_eq_true] at hq_ok ⊢
      rcases hq_ok with hnrq | hok
      · exact Or.inl hnrq
      · exact Or.inr (hphi_step q.2 q.1 hok)
    · rw [List.all_eq_true] at hbody ⊢
      intro sk' hsk'
      rw [List.zipIdx_map, List.zipIdx_map, List.mem_map] at hsk'
      obtain ⟨⟨s', k⟩, hskm', rfl⟩ := hsk'
      rw [List.mem_map] at hskm'
      obtain ⟨⟨s, k'⟩, hskm, heq⟩ := hskm'
      simp only [Prod.map, id_eq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hs_ok := hbody (⟨s.dsts, s.inst.skel⟩, k') (by
        rw [List.zipIdx_map]; exact List.mem_map.mpr ⟨(s, k'), hskm, rfl⟩)
      rw [List.all_eq_true] at hs_ok ⊢
      intro o' ho'
      have ho_map : o' ∈ s.inst.ops.map (aliasOp L) := by
        simpa [HStmt.mapOps, inst_skel_args_mapOps] using ho'
      obtain ⟨o, hom, rfl⟩ := List.mem_map.mp ho_map
      exact huse_step blk.id k' o (hs_ok o (by
        show o ∈ s.inst.args
        rw [← MemLeg.HInst.ops_eq_args]; exact hom))
    · rw [List.all_eq_true] at hterm ⊢
      intro o' ho'
      have ho_map : o' ∈ blk.term.ops.map (aliasOp L) := by
        simpa [term_skel_args_mapOps] using ho'
      obtain ⟨o, hom, rfl⟩ := List.mem_map.mp ho_map
      have hlen : (blk.body.map (HStmt.mapOps (aliasOp L))).length = blk.body.length := List.length_map ..
      rw [List.length_map, hlen]
      exact huse_step blk.id blk.body.length o (by
        simpa [List.length_map] using hterm o (by
          show o ∈ blk.term.args
          rw [← MemLeg.HTerm.ops_eq_args]; exact hom))

/-- Convenience wrapper for `defsOf` lookup of a statement result under `hPreWith`. -/
theorem defsOf_find?_stmt_of_hPreW {f : HFunc} {T : DomTree} (hP : hPreWith f.skel T = true)
    {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    {x : Nat} (hx : x ∈ s.dsts.map (·.1)) :
    (Steps.defsOf f.skel).find? x = some (.stmt b k) := by
  have hbm := List.mem_of_find?_eq_some hb
  have hbid : blk.id = b := by simpa using List.find?_some hb
  have hsk : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem hbm
  have hs' : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [HBlock.skel, hs]
  simpa [HBlock.skel, hbid] using defsOf_find?_stmt (UniqueDefs.of_ssa (hPreWith_ssa hP)) hsk hs' hx

end Fe.Sonatina.Stage3.Place.MapFuncPre
