import Fe.Sonatina.Cfg.Scope
import Fe.Sonatina.Stage3.Steps.AliasGen
import Fe.Sonatina.Stage3.Steps.BranchPruneRangeCheck
import Fe.Sonatina.Stage3.Steps.MapFuncPre
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.Compose

/-!
# The phis a pruned branch leaves with one operand (`s3/prune`, hop C)

After the dead edges are dropped, a phi whose entries are all one operand `o` is replaced by it: `v = phi (o p)` makes the uses of
`v` uses of `o`, and the phi is removed.  The aliases are `v ↦ o`, each located at the block entry that binds `v` (`AliasGen.AtEntry`: the
operand of the phi from each real predecessor is `o`, and `o` is in scope at the entry above the phis; `AtEntry.enter` makes it the
`AliasGen.AtEnter` that `Located` names), so a run owes nothing for them (`AliasGen.enterClient`: no fact, the entries are never
defined by a statement).  `mapFunc L f` keeps the phis, now unused, and `AdceH.checkFunc` removes them.

A phi whose operand is itself a phi the pass folds is folded in a later round: `entriesOf` takes the phis whose operand is not one that
the same round folds, `nextOf` is the function after the round, and `foldPhis` runs the rounds until the output.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt useOk)
open Fe.Sonatina.Stage3.Place.ImmFold
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem)
open Fe.Sonatina.Stage3.Place.AliasGen (AtEntry)

/-! ## The entries and their client -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)}

/-- The phis aliased to their operands: the same behaviour (`AliasGen.enterSim`, each `AtEntry` an `AtEnter`). -/
theorem entrySim (hP : hPre f = true) (hE : ∀ v o, L.lookup v = some o → ∃ ba, AtEntry f ba v o) (c : H.Ctx)
    (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f :=
  AliasGen.enterSim hP fun v o hl => (hE v o hl).imp fun _ h => h.enter

end sim

/-! ## The check -/

theorem atEntry_of_B {f : HFunc} (hP : hPre f = true) {v : Nat} {o : Operand}
    (h : atEntryB f (Steps.defsOf f.skel) f.dom v o = true) : ∃ ba, AtEntry f ba v o := by
  unfold atEntryB at h
  obtain ⟨b, hbm, h⟩ := List.any_eq_true.mp h
  obtain ⟨φ, hφ, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hdst, hinc⟩, hop⟩ := h
  refine ⟨b.id, b, φ, hblock?_of_mem hP hbm, hφ, hdst, fun q hq ⟨pblk, hpb, hsucc⟩ => ?_, fun x hx => ?_⟩
  · have hq' := List.all_eq_true.mp hinc q hq
    have hpm : pblk ∈ f.blocks := List.mem_of_find?_eq_some hpb
    have hid : pblk.id = q.2 := by simpa using List.find?_some hpb
    have hany : (f.blocks.any fun pb => pb.id == q.2 && pb.term.succs.contains b.id) = true :=
      List.any_eq_true.mpr ⟨pblk, hpm, by simp [hid, hsucc]⟩
    simp only [hany, Bool.not_true, Bool.false_or, beq_iff_eq] at hq'
    exact hq'
  · subst hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hop
    refine ⟨fun hm => ?_, Steps.useOk_sound (hPre_ids hP) hop.2⟩
    obtain ⟨φ', hφ', hd⟩ := List.mem_map.mp hm
    exact hop.1 φ' hφ' hd

theorem phiMap_mem_phis {b : HBlock} {v : Nat} {b' : HBlock} {φ' : Phi} :
    ∀ (ps : List Phi) (m : Steps.NatMap (HBlock × Phi)),
      (ps.foldr (fun φ acc => acc.insert φ.dst (b, φ)) m).find? v = some (b', φ') →
      (b' = b ∧ φ' ∈ ps ∧ φ'.dst = v) ∨ m.find? v = some (b', φ')
  | [], _, h => .inr h
  | φ :: ps, m, h => by
    simp only [List.foldr_cons, Steps.NatMap.find?_insert] at h
    split at h
    · rename_i heq
      cases h
      exact .inl ⟨rfl, by simp, heq.symm⟩
    · rcases phiMap_mem_phis ps m h with ⟨rfl, hm, hd⟩ | hm
      · exact .inl ⟨rfl, List.mem_cons_of_mem _ hm, hd⟩
      · exact .inr hm

theorem phiMap_mem_blocks {v : Nat} {b' : HBlock} {φ' : Phi} :
    ∀ (bs : List HBlock),
      (bs.foldr (fun (b : HBlock) (m : Steps.NatMap (HBlock × Phi)) =>
        b.phis.foldr (fun φ acc => acc.insert φ.dst (b, φ)) m) .empty).find? v = some (b', φ') →
      b' ∈ bs ∧ φ' ∈ b'.phis ∧ φ'.dst = v
  | [], h => by cases h
  | b :: bs, h => by
    simp only [List.foldr_cons] at h
    rcases phiMap_mem_phis b.phis _ h with ⟨rfl, hφ, hd⟩ | hm
    · exact ⟨by simp, hφ, hd⟩
    · obtain ⟨hb, hφ, hd⟩ := phiMap_mem_blocks bs hm
      exact ⟨List.mem_cons_of_mem _ hb, hφ, hd⟩

theorem phiMap_mem {f : HFunc} {v : Nat} {b : HBlock} {φ : Phi} (h : (phiMap f).find? v = some (b, φ)) :
    b ∈ f.blocks ∧ φ ∈ b.phis ∧ φ.dst = v :=
  phiMap_mem_blocks f.blocks h

theorem atEntry_of_BM {f : HFunc} (hP : hPre f = true) {v : Nat} {o : Operand}
    (h : atEntryBM f.blockMap (phiMap f) (Steps.defsOf f.skel) f.dom v o = true) : ∃ ba, AtEntry f ba v o := by
  unfold atEntryBM at h
  cases hpm : (phiMap f).find? v with
  | none => simp [hpm] at h
  | some p =>
    obtain ⟨b, φ⟩ := p
    simp only [hpm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hdst, hinc⟩, hop⟩ := h
    obtain ⟨hbm, hφ, _⟩ := phiMap_mem hpm
    refine ⟨b.id, b, φ, hblock?_of_mem hP hbm, hφ, hdst, fun q hq ⟨pblk, hpb, hsucc⟩ => ?_, fun x hx => ?_⟩
    · have hq' := List.all_eq_true.mp hinc q hq
      have hbmq : f.blockMap.find? q.2 = some pblk := (HFunc.blockMap_find? f q.2).trans hpb
      have hsc : pblk.term.succs.contains b.id = true := List.contains_iff_mem.mpr hsucc
      simp only [hbmq, hsc, Bool.not_true, Bool.false_or, beq_iff_eq] at hq'
      exact hq'
    · subst hx
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hop
      refine ⟨fun hm => ?_, Steps.useOk_sound (hPre_ids hP) hop.2⟩
      obtain ⟨φ', hφ', hd⟩ := List.mem_map.mp hm
      exact hop.1 φ' hφ' hd

theorem roundSim {structs : List (String × List Ty)} {globals : List HGlobal} {f : HFunc} {L : List (Nat × Operand)}
    (h : roundB structs globals f L = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (nextOf f L) f := by
  simp only [roundB, DomScope.hPreWith_of, DomScope.defs_of, DomScope.dom_of, ImmFold.mapFuncM_eq,
    Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hP, hL⟩, hA⟩ := h
  have hE : ∀ v o, L.lookup v = some o → ∃ ba, AtEntry f ba v o :=
    fun v o hl => atEntry_of_BM hP (hL (v, o) (Steps.mem_of_lookup hl))
  have hP' := MapFuncPre.hPreWith_mapFunc hP (AliasGen.LocatedMixW.covered hP fun v o hl =>
    .inr ((hE v o hl).imp fun _ ha => ha.enter))
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I))
    (E₃ := Rel.subEnv (HLang c I)) (AdceH.checkFuncNoPre_sound hP' hA c I hc hg) (entrySim hP hE c I)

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

private theorem atEnterW_of_atEntryBM {f : HFunc} {T : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel T = true) {v : Nat} {o : Operand}
    (h : atEntryBM f.blockMap (phiMap f) (Steps.defsOf f.skel) T v o = true) :
    ∃ ba, AliasGen.AtEnterW f T L ba v o := by
  unfold atEntryBM at h
  cases hpm : (phiMap f).find? v with
  | none => simp [hpm] at h
  | some p =>
    obtain ⟨b, φ⟩ := p
    simp only [hpm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hdst, hinc⟩, hop⟩ := h
    obtain ⟨hbm, hφ, _⟩ := phiMap_mem hpm
    have hids_sk : (f.skel.blocks.map (·.id)).Nodup := DefinedH.hPreWith_ids hP
    have hids : (f.blocks.map (·.id)).Nodup := by
      simpa [HFunc.skel, List.map_map, Function.comp_def] using hids_sk
    refine ⟨b.id, b, φ, find?_block_of_mem_nodup hids hbm, hφ, hdst, fun x hx => ?_, fun q hq ⟨pblk, hpb, hsucc⟩ t ht => ?_⟩
    · subst hx
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hop
      exact Steps.useOk_sound hids_sk hop.2
    · have hq' := List.all_eq_true.mp hinc q hq
      have hbmq : f.blockMap.find? q.2 = some pblk := (HFunc.blockMap_find? f q.2).trans hpb
      have hsc : pblk.term.succs.contains b.id = true := List.contains_iff_mem.mpr hsucc
      simp only [hbmq, hsc, Bool.not_true, Bool.false_or, beq_iff_eq] at hq'
      have hto : t = o := by
        cases ho : o with
        | imm _ _ =>
          rw [ho] at ht
          rcases ht with ⟨_, _, heq, _⟩ | ⟨_, hEq⟩
          · cases heq
          · exact hEq
        | var x =>
          rw [ho] at ht hop
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hop
          rcases ht with ⟨φ', hφ', hdst', _⟩ | ⟨_, hEq⟩
          · cases hdst'; exact absurd rfl (hop.1 φ' hφ')
          · exact hEq
      exact Or.inl (hq'.trans hto.symm)

/-- Soundness of `roundBWithDom` for any supplied validated dominator tree `T`. -/
theorem roundSimWithDom {structs : List (String × List Ty)} {globals : List HGlobal} {T : Steps.DomTree}
    {f : HFunc} {L : List (Nat × Operand)}
    (h : roundBWithDom structs globals T f L = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (nextOf f L) f := by
  simp only [roundBWithDom, ImmFold.mapFuncM_eq, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hP, hL⟩, hA⟩ := h
  have hE : ∀ v o, L.lookup v = some o → ∃ ba, AliasGen.AtEnterW f T L ba v o :=
    fun v o hl => atEnterW_of_atEntryBM hP (hL (v, o) (Steps.mem_of_lookup hl))
  have hP' := MapFuncPre.hPreWith_mapFunc hP (AliasGen.LocatedMixW.covered hP fun v o hl => .inr (hE v o hl))
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I))
    (E₃ := Rel.subEnv (HLang c I)) (AdceH.checkFuncNoPre_sound hP' hA c I hc hg) (AliasGen.enterSimW hP hE)

/-- Soundness of `foldPhisWithDom` for any supplied validated dominator tree `T`. -/
theorem foldPhisWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal} {T : Steps.DomTree}
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    ∀ (n : Nat) {f f' : HFunc}, foldPhisWithDom structs globals T n f f' = true →
      FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f
  | 0, f, f', h => by
    have := of_decide_eq_true h
    subst this
    exact FuncSim.refl (fundH c I) _
  | n + 1, f, f', h => by
    simp only [foldPhisWithDom, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨-, hr⟩, hn⟩
    · have := of_decide_eq_true h
      subst this
      exact FuncSim.refl (fundH c I) _
    · exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I))
        (E₃ := Rel.subEnv (HLang c I)) (foldPhisWithDom_sound c I hc hg n hn) (roundSimWithDom hr c I hc hg)

theorem foldPhis_sound {structs : List (String × List Ty)} {globals : List HGlobal} (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    ∀ (n : Nat) {f f' : HFunc}, foldPhis structs globals n f f' = true →
      FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f
  | 0, f, f', h => by
    have := of_decide_eq_true h
    subst this
    exact FuncSim.refl (fundH c I) _
  | n + 1, f, f', h => by
    simp only [foldPhis, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨-, hr⟩, hn⟩
    · have := of_decide_eq_true h
      subst this
      exact FuncSim.refl (fundH c I) _
    · exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I))
        (E₃ := Rel.subEnv (HLang c I)) (foldPhis_sound c I hc hg n hn) (roundSim hr c I hc hg)

end Fe.Sonatina.Stage3.Place.BranchPrune
