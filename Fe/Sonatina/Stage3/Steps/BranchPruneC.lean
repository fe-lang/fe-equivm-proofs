import Fe.Sonatina.Cfg.Scope
import Fe.Sonatina.Stage3.Steps.AliasGen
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

/-- `v ↦ o` is located at the entry of a block as `AtEntry` asks, as a check. -/
def atEntryB (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (v : Nat) (o : Operand) : Bool :=
  f.blocks.any fun b => b.phis.any fun φ => φ.dst == v &&
    φ.incoming.all (fun q => !(f.blocks.any fun pb => pb.id == q.2 && pb.term.succs.contains b.id) || q.1 == o) &&
    match o with
    | .imm _ _ => true
    | .var x => !(b.phis.any (·.dst == x)) && useOk D T b.id 0 (.var x)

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

/-- The phis of `f` that `f'` lacks. -/
def droppedPhis (f f' : HFunc) : List Nat :=
  let ids' := f'.idSet
  f.blocks.flatMap fun b => b.phis.filterMap fun φ => if inSet ids' φ.dst then none else some φ.dst

/-- A round: each phi `f'` lacks all of whose entries are one operand that is no phi the round folds, aliased to it. -/
def entriesOf (f f' : HFunc) : List (Nat × Operand) :=
  let ids' := f'.idSet
  let dropped := natSet (droppedPhis f f')
  f.blocks.flatMap fun b => b.phis.filterMap fun φ =>
    if inSet ids' φ.dst then none else
    match φ.incoming with
    | [] => none
    | q :: qs =>
      if qs.all (·.1 == q.1) && (match q.1 with | .var x => !inSet dropped x | .imm _ _ => true) then
        some (φ.dst, q.1)
      else none

/-- The function after a round: the uses of the aliased phis replaced, and the phis removed. -/
def nextOf (f : HFunc) (L : List (Nat × Operand)) : HFunc :=
  let g := mapFunc L f
  let lset := natSet (L.map (·.1))
  { g with blocks := g.blocks.map fun b => { b with phis := b.phis.filter fun φ => !inSet lset φ.dst } }

/-- Map each phi destination of `f` to its block and phi (`phiMap_mem`). -/
def phiMap (f : HFunc) : Steps.NatMap (HBlock × Phi) :=
  f.blocks.foldr (fun b m => b.phis.foldr (fun φ m => m.insert φ.dst (b, φ)) m) .empty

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

/-- `atEntryB` using precomputed `blockMap` and `phiMap` (`atEntry_of_BM`). -/
def atEntryBM (bm : Steps.NatMap HBlock) (pm : Steps.NatMap (HBlock × Phi)) (D : Steps.NatMap Steps.Def)
    (T : Steps.DomTree) (v : Nat) (o : Operand) : Bool :=
  match pm.find? v with
  | some (b, φ) =>
    φ.dst == v &&
      φ.incoming.all (fun q => !(match bm.find? q.2 with | some pb => pb.term.succs.contains b.id | none => false) || q.1 == o) &&
      match o with
      | .imm _ _ => true
      | .var x => !(b.phis.any (·.dst == x)) && useOk D T b.id 0 (.var x)
  | none => false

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

/-- A round as a check: the entries are located at block entries, and the phis are the dead code of the substituted function. -/
def roundB (structs : List (String × List Ty)) (globals : List HGlobal) (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  let S := DomScope.of f
  let bm := f.blockMap
  let pm := phiMap f
  hPreWith S.skel S.dom && L.all (fun p => atEntryBM bm pm S.defs S.dom p.1 p.2) &&
    AdceH.checkFunc structs globals (mapFunc L f) (nextOf f L)

theorem roundSim {structs : List (String × List Ty)} {globals : List HGlobal} {f : HFunc} {L : List (Nat × Operand)}
    (h : roundB structs globals f L = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (nextOf f L) f := by
  simp only [roundB, DomScope.hPreWith_of, DomScope.defs_of, DomScope.dom_of, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hP, hL⟩, hA⟩ := h
  refine FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I))
    (E₃ := Rel.subEnv (HLang c I)) (AdceH.checkFunc_sound hA c I hc hg) (entrySim hP (fun v o hl => ?_) c I)
  exact atEntry_of_BM hP (hL (v, o) (Steps.mem_of_lookup hl))

/-- The rounds, at most `n`, from `f` to `f'`. -/
def foldPhis (structs : List (String × List Ty)) (globals : List HGlobal) : Nat → HFunc → HFunc → Bool
  | 0, f, f' => decide (f = f')
  | n + 1, f, f' =>
    decide (f = f') ||
      (let L := entriesOf f f'
       !L.isEmpty && roundB structs globals f L && foldPhis structs globals n (nextOf f L) f')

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
