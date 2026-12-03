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

end Fe.Sonatina.Stage3.Place.ExpandAbi
