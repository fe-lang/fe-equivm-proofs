import Fe.Sonatina.Stage3.Steps.MemLegSound
import Fe.Sonatina.Stage3.Steps.Tunnel

/-!
# The memory legalization with empty blocks removed (`s3/memleg3`)

`mem_cleanup`'s output is not always the legalization's: the legalization leaves some blocks empty
(the ones that only `agg.make` and `extract_value` aggregates, which are virtual), and the cleanup
removes those that only `jump`.  The pair `(f, f')` is checked through an intermediate function `g`
(`mid`, untrusted): `f`'s blocks and terminators and value phis, renamed as the legalization does,
with `f'`'s statements for the blocks `f'` has and none for the ones it lacks.  `MemLeg.checkFunc f g`
says `g` is the legalization of `f`, `Cfg.checkTunnelH g f'` that `f'` is `g` without empty `jump`
blocks (`Tunnel.lean`).

Each hop is a refinement, but a `FuncSim` does not compose (`Cfg/Sim.lean`), so the step composes them
at the sections: the section with the intermediate functions in place of the output's is refined by
the output's (`Tunnel.secCheckUpdate_sound`), and the section with the input's functions put back is
refined by it (`MemLeg.secCheckUpdate_sound`).
-/

namespace Fe.Sonatina.Stage3.Place.MemLegTunnel

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.MemLeg

/-- The intermediate function (untrusted): `f`'s blocks, in order, each with `f`'s value phis and
    terminator renamed by the map `infer` reads off the pair, and the statements of the output's
    block of that id, or none. -/
def mid (structs : List (String × List Ty)) (f f' : HFunc) : Option HFunc :=
  let g₀ : HFunc := { f' with blocks := f.blocks.map fun b =>
    { b with phis := b.phis.filter (fun φ => Ty.value φ.ty),
             body := ((f'.blocks.find? (·.id == b.id)).map (·.body)).getD [] } }
  (infer structs f g₀ true).map fun m =>
    { g₀ with blocks := g₀.blocks.map fun b =>
      { b with phis := b.phis.map (mapPhi (renOp m.rn)), term := b.term.mapOps (renOp m.rn) } }

/-- A pair is accepted by the legalization of the pair, or of the pair through the intermediate
    function. -/
def checkPair (structs : List (String × List Ty)) (f f' : HFunc) : Bool :=
  checkFunc structs f f' ||
    match mid structs f f' with
    | some g => checkFunc structs f g && checkTunnelH g f'
    | none => false

/-- The function the pair is checked through: the output's if it is accepted as it is (or is the
    input), else the intermediate one. -/
def gOf (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  if (decide (f' = f) || checkFunc structs f f') = true then f' else (mid structs f f').getD f'

theorem mid_name {structs : List (String × List Ty)} {f f' g : HFunc}
    (h : mid structs f f' = some g) : g.name = f'.name := by
  unfold mid at h
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem gOf_name (structs : List (String × List Ty)) (f f' : HFunc) :
    (gOf structs f f').name = f'.name := by
  unfold gOf
  split
  · rfl
  · cases hm : mid structs f f' with
    | none => rfl
    | some g => exact mid_name hm

/-- The check of a section's changed functions: each is the section's, or accepted as such, or
    through its intermediate function. -/
def secCheckT (S' : HSection) (pre : List HFunc) : Bool :=
  decide (pre.map (·.name)).Nodup &&
    pre.all fun f => match S'.module.func? f.name with
      | none => false
      | some f' => decide (f' = f) || checkPair S'.module.structs f f'

/-- Each function of `pre` is the function of its name in `S'`, accepted as the legalization of it,
    or accepted through the removal of empty blocks. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  MemLeg.secCheckUpdate S' pre || secCheckT S' pre

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by
    `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem find?_name_nodup : ∀ {l : List HFunc}, (l.map (·.name)).Nodup → ∀ {x : HFunc}, x ∈ l →
    l.find? (·.name == x.name) = some x
  | [], _, _, hx => by simp at hx
  | y :: l, hnd, x, hx => by
    obtain ⟨hy, hl⟩ := List.nodup_cons.mp hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hne : y.name ≠ x.name := fun h => hy (List.mem_map.mpr ⟨x, hx, h.symm⟩)
      have : (y.name == x.name) = false := by simpa using hne
      rw [this]
      exact find?_name_nodup hl hx

theorem update_update {S : HSection} {mids pre : List HFunc}
    (hnames : ∀ g ∈ mids, ∃ f ∈ pre, f.name = g.name) :
    (S.update mids).update pre = S.update pre := by
  unfold HSection.update HModule.update
  simp only [List.map_map]
  congr 3
  funext g
  simp only [Function.comp]
  cases h : mids.find? (·.name == g.name) with
  | none => rfl
  | some g' =>
    have hg'n : g'.name = g.name := by simpa using List.find?_some h
    obtain ⟨f, hf, hfn⟩ := hnames g' (List.mem_of_find?_eq_some h)
    have hex : pre.find? (·.name == g.name) ≠ none := by
      intro hn
      have := List.find?_eq_none.mp hn f hf
      simp [hfn, hg'n] at this
    simp only [Option.getD_some, hg'n]
    cases hp : pre.find? (·.name == g.name) with
    | none => exact absurd hp hex
    | some r => rfl

theorem gOf_cases {structs : List (String × List Ty)} {f f' : HFunc}
    (h : f' = f ∨ checkPair structs f f' = true) :
    (gOf structs f f' = f' ∧ (f' = f ∨ checkFunc structs f f' = true)) ∨
      ∃ g, mid structs f f' = some g ∧ gOf structs f f' = g ∧ checkFunc structs f g = true ∧
        checkTunnelH g f' = true := by
  by_cases hc : (decide (f' = f) || checkFunc structs f f') = true
  · left
    refine ⟨by unfold gOf; rw [ite_eq_left hc], ?_⟩
    simpa using hc
  · right
    have hc' : decide (f' = f) = false ∧ checkFunc structs f f' = false := by
      simpa using hc
    have hp : checkPair structs f f' = true := by
      rcases h with h | h
      · simp [h] at hc'
      · exact h
    simp only [checkPair, hc'.2, Bool.false_or] at hp
    cases hm : mid structs f f' with
    | none => rw [hm] at hp; simp at hp
    | some g =>
      rw [hm] at hp
      simp only [Bool.and_eq_true] at hp
      exact ⟨g, rfl, by unfold gOf; rw [ite_eq_right hc, hm]; rfl, hp.1, hp.2⟩

theorem secCheckT_sound {S' : HSection} {pre : List HFunc} (h : secCheckT S' pre = true) :
    H.SecRefines (S'.update pre) S' := by
  simp only [secCheckT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hnd, hall⟩ := h
  have hinfo : ∀ f ∈ pre, ∃ f', S'.module.func? f.name = some f' ∧
      (f' = f ∨ checkPair S'.module.structs f f' = true) := by
    intro f hfm
    have := hall f hfm
    cases hfn : S'.module.func? f.name with
    | none => rw [hfn] at this; simp at this
    | some f' =>
      rw [hfn] at this
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      exact ⟨f', rfl, this⟩
  let hf : HFunc → HFunc := fun f => match S'.module.func? f.name with
    | some f' => gOf S'.module.structs f f'
    | none => f
  let mids := pre.map hf
  have hfname : ∀ f ∈ pre, (hf f).name = f.name := by
    intro f hfm
    obtain ⟨f', hfn, -⟩ := hinfo f hfm
    have hn : f'.name = f.name := by simpa using List.find?_some hfn
    simp only [hf, hfn, gOf_name, hn]
  have hmnd : (mids.map (·.name)).Nodup := by
    have : mids.map (·.name) = pre.map (·.name) := by
      simp only [mids, List.map_map]
      exact List.map_congr_left (fun f hfm => hfname f hfm)
    rw [this]
    exact hnd
  have hmfind : ∀ f ∈ pre, mids.find? (·.name == f.name) = some (hf f) := by
    intro f hfm
    have := find?_name_nodup hmnd (List.mem_map_of_mem (f := hf) hfm)
    rwa [hfname f hfm] at this
  have hSA : H.SecRefines (S'.update mids) S' := by
    refine Tunnel.secCheckUpdate_sound ?_
    simp only [Tunnel.secCheckUpdate, List.all_eq_true]
    intro g hgm
    obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hgm
    obtain ⟨f', hfn, hcase⟩ := hinfo f hfm
    have hg : hf f = gOf S'.module.structs f f' := by simp [hf, hfn]
    rw [hfname f hfm, hfn]
    simp only [hg]
    rcases gOf_cases hcase with ⟨hg1, -⟩ | ⟨g, -, hg2, -, hg4⟩
    · rw [hg1]; simp
    · rw [hg2]; simp [hg4]
  have hSB : H.SecRefines ((S'.update mids).update pre) (S'.update mids) := by
    refine MemLeg.secCheckUpdate_sound ?_
    simp only [MemLeg.secCheckUpdate, S13.lookupName_nameMap, List.all_eq_true]
    intro f hfm
    obtain ⟨f', hfn, hcase⟩ := hinfo f hfm
    have hg : hf f = gOf S'.module.structs f f' := by simp [hf, hfn]
    have hfn' : f'.name = f.name := by simpa using List.find?_some hfn
    have hfunc : (S'.update mids).module.funcs.find? (·.name == f.name) =
        some (gOf S'.module.structs f f') := by
      have := HModule.update_func? S'.module mids f.name
      change (S'.module.update mids).func? f.name = _
      rw [this, hfn]
      simp only [Option.map_some]
      rw [hfn', hmfind f hfm, hg]
      rfl
    rw [hfunc]
    simp only [HSection.update, HModule.update_structs]
    rcases gOf_cases hcase with ⟨hg1, hg2⟩ | ⟨g, -, hg2, hg3, -⟩
    · rw [hg1]
      rcases hg2 with hg2 | hg2
      · simp [hg2]
      · simp [hg2]
    · rw [hg2]; simp [hg3]
  have hmn : ∀ g ∈ mids, ∃ f ∈ pre, f.name = g.name := fun g hg => by
    obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hg
    exact ⟨f, hfm, (hfname f hfm).symm⟩
  rw [← update_update hmn]
  exact hSB.trans hSA

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact MemLeg.secCheckUpdate_sound h
  · exact secCheckT_sound h

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-- The code reads each global of the sections of `h'` at its symbol, so it does those of the
    object with the functions put back. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic := hr

end Fe.Sonatina.Stage3.Place.MemLegTunnel
