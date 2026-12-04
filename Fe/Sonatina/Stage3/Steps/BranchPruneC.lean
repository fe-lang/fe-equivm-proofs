import Fe.Sonatina.Stage3.Steps.AliasGen
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.Compose

/-!
# The phis a pruned branch leaves with one operand (`s3/prune`, hop C)

After the dead edges are dropped, a phi whose entries are all one operand `o` is replaced by it: `v = phi (o p)` makes the uses of
`v` uses of `o`, and the phi is removed.  The aliases are `v ↦ o`, each located at the block entry that binds `v` (`AliasGen.AtEntry`: the
operand of the phi from each real predecessor is `o`, and `o` is in scope at the entry above the phis), so a run owes nothing for
them (`entryClient`: no fact, the entries are never defined by a statement).  `mapFunc L f` keeps the phis, now unused, and
`AdceH.checkFunc` removes them.

A phi whose operand is itself a phi the pass folds is folded in a later round: `entriesOf` takes the phis whose operand is not one that
the same round folds, `nextOf` is the function after the round, and `foldPhis` runs the rounds until the output.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt useOk)
open Fe.Sonatina.Stage3.Place.ImmFold
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem)
open Fe.Sonatina.Stage3.Place.AliasGen (AtEntry Located)

/-! ## The entries and their client -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)}

/-- Entries all located at a block entry: the aliases of a run owe nothing. -/
def entryClient (hP : hPre f = true) (hE : ∀ v o, L.lookup v = some o → ∃ ba, AtEntry f ba v o) :
    AliasGen.Client f L c I where
  P _ _ _ := True
  stepOk _ _ _ _ _ _ _ := trivial
  stepCall _ _ _ _ _ _ _ := trivial
  hidStep hb hr hs _ _ _ _ := fun v o hl hd hv _ =>
    (AliasGen.entry_not_defined hP (hE v o hl).choose_spec hb hr hs hv hd).elim
  hidCall hb hr hs _ _ _ _ := fun v o hl hd hv _ =>
    (AliasGen.entry_not_defined hP (hE v o hl).choose_spec hb hr hs hv hd).elim
  Pb _ _ _ := True
  zero _ _ _ _ _ := trivial
  edge _ _ _ _ _ := trivial
  init _ _ := trivial

/-- The phis aliased to their operands: the same behaviour. -/
theorem entrySim (hP : hPre f = true) (hE : ∀ v o, L.lookup v = some o → ∃ ba, AtEntry f ba v o) (c : H.Ctx)
    (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f :=
  AliasGen.aliasSim_gen hP (fun v o hl => .inr (hE v o hl))
    (AliasGen.covered_of hP fun v x hl _ _ _ hb hr hv =>
      AliasGen.covered_entry hP (hE v (.var x) hl).choose_spec hb hr hv x rfl)
    (entryClient hP hE)

end sim

/-! ## The check -/

/-- `v ↦ o` is located at the entry of a block as `AtEntry` asks, as a check. -/
def atEntryB (f : HFunc) (v : Nat) (o : Operand) : Bool :=
  f.blocks.any fun b => b.phis.any fun φ => φ.dst == v &&
    φ.incoming.all (fun q => !(f.blocks.any fun pb => pb.id == q.2 && pb.term.succs.contains b.id) || q.1 == o) &&
    match o with
    | .imm _ _ => true
    | .var x => !(b.phis.any (·.dst == x)) && useOk (Steps.defsOf f.skel) f.dom b.id 0 (.var x)

theorem atEntry_of_B {f : HFunc} (hP : hPre f = true) {v : Nat} {o : Operand} (h : atEntryB f v o = true) :
    ∃ ba, AtEntry f ba v o := by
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
  f.blocks.flatMap fun b => b.phis.filterMap fun φ => if f'.ids.contains φ.dst then none else some φ.dst

/-- A round: each phi `f'` lacks all of whose entries are one operand that is no phi the round folds, aliased to it. -/
def entriesOf (f f' : HFunc) : List (Nat × Operand) :=
  let dropped := droppedPhis f f'
  f.blocks.flatMap fun b => b.phis.filterMap fun φ =>
    if f'.ids.contains φ.dst then none else
    match φ.incoming with
    | [] => none
    | q :: qs =>
      if qs.all (·.1 == q.1) && (match q.1 with | .var x => !dropped.contains x | .imm _ _ => true) then
        some (φ.dst, q.1)
      else none

/-- The function after a round: the uses of the aliased phis replaced, and the phis removed. -/
def nextOf (f : HFunc) (L : List (Nat × Operand)) : HFunc :=
  let g := mapFunc L f
  { g with blocks := g.blocks.map fun b => { b with phis := b.phis.filter fun φ => !(L.map (·.1)).contains φ.dst } }

/-- A round as a check: the entries are located at block entries, and the phis are the dead code of the substituted function. -/
def roundB (structs : List (String × List Ty)) (globals : List HGlobal) (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  hPre f && L.all (fun p => atEntryB f p.1 p.2) && AdceH.checkFunc structs globals (mapFunc L f) (nextOf f L)

theorem roundSim {structs : List (String × List Ty)} {globals : List HGlobal} {f : HFunc} {L : List (Nat × Operand)}
    (h : roundB structs globals f L = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (nextOf f L) f := by
  simp only [roundB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hP, hL⟩, hA⟩ := h
  refine FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I))
    (E₃ := Rel.subEnv (HLang c I)) (AdceH.checkFunc_sound hA c I hc hg) (entrySim hP (fun v o hl => ?_) c I)
  exact atEntry_of_B hP (hL (v, o) (Steps.mem_of_lookup hl))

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
