import Fe.Sonatina.Stage3.Steps.ExpandAbiSpec

/-!
# Binding the results of a call (`s3/s5`)

`bindVals` of distinct declarations reads back as the values it bound (`bindVals_mapM`), and exists
when the values fit (`bindVals_exists`); the declarations of one statement of a function in strict
SSA form are distinct (`stmt_dsts_nodup`).
-/

namespace Fe.Sonatina.Stage3.Place.ExpandAbi

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.MemLeg (uniqueDefs_of)

theorem stmt_dsts_nodup_skel {F : Func} (hU : Steps.UniqueDefs F) {blk : Block} (hb : blk ∈ F.blocks)
    {j : Nat} {s : Stmt} (hs : blk.body[j]? = some s) : (s.dsts.map (·.1)).Nodup := by
  unfold Steps.UniqueDefs Steps.defList at hU
  rw [List.map_append, List.nodup_append] at hU
  have h2 := hU.2.1
  rw [List.map_flatMap, List.nodup_flatMap] at h2
  have h3 := h2.1 blk hb
  rw [List.map_append, List.nodup_append] at h3
  have h4 := h3.2.1
  rw [List.map_flatMap, List.nodup_flatMap] at h4
  have h5 := h4.1 (s, j) (List.mem_zipIdx_iff_getElem?.mpr hs)
  simpa [List.map_map, Function.comp_def] using h5

theorem stmt_dsts_nodup {f : HFunc} (hP : hPre f = true) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) {j : Nat} {s : HStmt} (hs : blk.body[j]? = some s) :
    (s.dsts.map (·.1)).Nodup := by
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hs' : blk.skel.body[j]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  exact stmt_dsts_nodup_skel (uniqueDefs_of hP) hmem hs'

theorem forall₂_zip {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ z ∈ l₁.zip l₂, R z.1 z.2
  | _, _, .nil, z, hz => by simp at hz
  | _, _, .cons h hs, z, hz => by
    simp only [List.zip_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact h
    · exact forall₂_zip hs z hz

theorem bindVals_exists {structs : List (String × List Ty)} {env : HEnv} {ds : List (Nat × Ty)}
    {vs : List H.Val} (h : List.Forall₂ (fun d v => v.fitsIn structs d.2 = true) ds vs) :
    ∃ env₁, H.bindVals structs env ds vs = some env₁ :=
  ⟨_, Cfg.AdceH.bindVals_iff.mpr ⟨h.length_eq, forall₂_zip h, rfl⟩⟩

theorem bindVals_mapM {structs : List (String × List Ty)} :
    ∀ {ds : List (Nat × Ty)} {vs : List H.Val} {env env₁ : HEnv},
      H.bindVals structs env ds vs = some env₁ → (ds.map (·.1)).Nodup →
      ds.mapM (fun p => env₁[p.1]?) = some vs
  | [], vs, env, env₁, h, _ => by
    obtain ⟨hlen, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp h
    cases vs with
    | nil => rfl
    | cons v vs => simp at hlen
  | d :: ds, [], env, env₁, h, _ => by
    obtain ⟨hlen, -, -⟩ := Cfg.AdceH.bindVals_iff.mp h
    simp at hlen
  | d :: ds, v :: vs, env, env₁, h, hnd => by
    obtain ⟨hlen, hfit, rfl⟩ := Cfg.AdceH.bindVals_iff.mp h
    have hb' : H.bindVals structs (env.insert d.1 v) ds vs =
        some ((ds.zip vs).foldl (fun e x => e.insert x.1.1 x.2) (env.insert d.1 v)) :=
      Cfg.AdceH.bindVals_iff.mpr ⟨by simpa using hlen, fun z hz =>
        hfit z (by simp [List.zip_cons_cons, hz]), by simp [List.zip_cons_cons]⟩
    have hnd' : (ds.map (·.1)).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
    have hnm : d.1 ∉ ds.map (·.1) := (List.nodup_cons.mp (by simpa using hnd)).1
    refine (MemLeg.mapM_cons_some _ d ds (v :: vs)).mpr ⟨v, vs, ?_, bindVals_mapM hb' hnd', rfl⟩
    have hfold : List.foldl (fun env x => Std.TreeMap.insert env x.1.1 x.2) env ((d :: ds).zip (v :: vs)) =
        (ds.zip vs).foldl (fun e x => e.insert x.1.1 x.2) (env.insert d.1 v) := by
      simp [List.zip_cons_cons]
    rw [hfold, (bindVals_get hb').1 d.1 hnm]
    simp [insert_get]

theorem mapM_exists_of_forall {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b) → ∃ bs, l.mapM f = some bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨bs, hbs⟩ := mapM_exists_of_forall (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    exact ⟨b :: bs, (MemLeg.mapM_cons_some f a l _).mpr ⟨b, bs, hb, hbs, rfl⟩⟩

theorem forall₂_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], r, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact .nil
  | a :: l, r, h => by
    obtain ⟨b, bs, hb, hl, rfl⟩ := (MemLeg.mapM_cons_some f a l r).mp h
    exact .cons hb (forall₂_of_mapM hl)

theorem forall₂_two {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {r : List β}, List.Forall₂ R l r → List.Forall₂ S l r →
      ∀ a ∈ l, ∃ b, R a b ∧ S a b
  | _, _, .nil, _, a, ha => by simp at ha
  | _, _, .cons h₁ hs₁, .cons h₂ hs₂, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, h₁, h₂⟩
    · exact forall₂_two hs₁ hs₂ a ha

theorem forall₂_map_left {α β γ : Type} {R : γ → β → Prop} {g : α → γ} :
    ∀ {l : List α} {r : List β}, List.Forall₂ R (l.map g) r ↔ List.Forall₂ (fun a b => R (g a) b) l r := by
  intro l r
  exact List.forall₂_map_left_iff

theorem opFits_fits {structs : List (String × List Ty)} {f : HFunc} {e : HEnv} {o : Operand} {T : Ty}
    {v : H.Val} (h : opFits structs f.decls T o = true) (hok : OperandOk f structs e o)
    (hv : H.evalOp e o = some v) : v.fitsIn structs T = true := by
  cases o with
  | imm bits n =>
    have hv' : v = .int bits n := (Option.some.inj hv).symm
    subst hv'
    simpa [opFits] using h
  | var x =>
    obtain ⟨val, hval, hfit⟩ := hok
    obtain rfl : val = v := Option.some.inj (hval.symm.trans hv)
    have hl : f.decls.lookup x = some T := by simpa [opFits] using h
    exact hfit x T rfl (decl_of_lookup hl)

theorem mapM_forall₂_fits {structs : List (String × List Ty)} {f : HFunc} {e : HEnv} :
    ∀ {os : List Operand} {Ts : List Ty} {vs : List H.Val},
      List.Forall₂ (fun o T => opFits structs f.decls T o = true) os Ts →
      (∀ o ∈ os, OperandOk f structs e o) → os.mapM (H.evalOp e) = some vs →
      List.Forall₂ (fun v T => v.fitsIn structs T = true) vs Ts
  | _, _, _, .nil, _, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; exact .nil
  | o :: os, T :: Ts, vs, .cons h₁ hs, hok, h => by
    obtain ⟨v, vs', hv, hvs, rfl⟩ := (MemLeg.mapM_cons_some _ o os vs).mp h
    exact .cons (opFits_fits h₁ (hok o (List.mem_cons_self ..)) hv)
      (mapM_forall₂_fits hs (fun o' ho' => hok o' (List.mem_cons_of_mem _ ho')) hvs)

theorem key_of_block {F : Func} {v : Nat} (blk : Block) (hblk : blk ∈ F.blocks)
    (hv : (∃ phi ∈ blk.phis, phi.dst = v) ∨
      (∃ (j : Nat) (s : Stmt), blk.body[j]? = some s ∧ v ∈ s.dsts.map (·.1))) :
    v ∈ (Steps.defList F).map (·.1) := by
  rcases hv with ⟨phi, hphi, rfl⟩ | ⟨j, s, hs, hv⟩
  · refine List.mem_map.mpr ⟨(phi.dst, .phi blk.id), ?_, rfl⟩
    simp only [Steps.defList, List.mem_append]
    right
    exact List.mem_flatMap.mpr ⟨blk, hblk, List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨phi, hphi, rfl⟩))⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
    refine List.mem_map.mpr ⟨(d.1, .stmt blk.id j), ?_, rfl⟩
    simp only [Steps.defList, List.mem_append]
    right
    exact List.mem_flatMap.mpr ⟨blk, hblk, List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨(s, j), List.mem_zipIdx_iff_getElem?.mpr hs, List.mem_map.mpr ⟨d, hd, rfl⟩⟩))⟩

theorem definedIn_key {F : Func} {d v : Nat} (h : Steps.DefinedIn F d v) :
    v ∈ (Steps.defList F).map (·.1) := by
  obtain ⟨blk, hblk, hdef⟩ := h
  refine key_of_block blk (List.mem_of_find?_eq_some hblk) ?_
  rcases hdef with hphi | ⟨s, hs, hv⟩
  · obtain ⟨phi, hphi', rfl⟩ := List.mem_map.mp hphi
    exact .inl ⟨phi, hphi', rfl⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
    exact .inr ⟨i, s, hi, hv⟩

theorem domAt_key {F : Func} {T : Steps.DomTree} {b k v : Nat} (h : Steps.DomAt F T b k v) :
    v ∈ (Steps.defList F).map (·.1) := by
  rcases h with hp | ⟨blk, hb, hphi | ⟨j, hj, s, hs, hv⟩⟩ | ⟨d, hne, hanc, hdef⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    refine List.mem_map.mpr ⟨(p.1, .param), ?_, rfl⟩
    simp only [Steps.defList, List.mem_append]
    left
    exact List.mem_map.mpr ⟨p, hp', rfl⟩
  · obtain ⟨phi, hphi', rfl⟩ := List.mem_map.mp hphi
    exact key_of_block blk (List.mem_of_find?_eq_some hb) (.inl ⟨phi, hphi', rfl⟩)
  · exact key_of_block blk (List.mem_of_find?_eq_some hb) (.inr ⟨j, s, hs, hv⟩)
  · exact definedIn_key hdef

theorem forall₂_swap {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {r : List β}, List.Forall₂ R l r → List.Forall₂ (fun b a => R a b) r l
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (forall₂_swap hs)

theorem params_nodup {F : Func} (hU : Steps.UniqueDefs F) : (F.params.map (·.1)).Nodup := by
  unfold Steps.UniqueDefs Steps.defList at hU
  rw [List.map_append, List.nodup_append] at hU
  simpa [List.map_map, Function.comp_def] using hU.1

end Fe.Sonatina.Stage3.Place.ExpandAbi
