import Fe.Sonatina.Stage3.Steps.TrivPhi
import Fe.Sonatina.Stage3.Steps.Merge
import Fe.Sonatina.Cfg.AdceNorm

/-!
# The block cleanup of the module optimizer: `CleanupX` (`s4/passes/DESIGN-EXT-CONTROL.md` §4.1, tip C4)

`CfgCleanup` (`optim/cfg_cleanup.rs`) does more in one step than `Merge` (the merging and removal of blocks, `Cfg/MergeCheck.lean`) or
`TrivPhi` (trivial phis in place) accepts alone: it forwards blocks whose phis nothing uses (CC1d), substitutes trivial phis while it
merges (CC2), and makes a branch whose targets reach one block a `jump` (CC3).  `checkFunc S f f'` is four landed hops through
functions it infers from the pair (untrusted; each hop is checked by its own proved checker):

* **hop A** (`AliasGen.enterSim`, as `TrivPhi`): each phi `f'` lacks whose operands are one operand is aliased to it (`TrivPhi.infer`;
  `AliasGen.atEnterB` checks each entry at its block's entry): `f₁ = ImmFold.mapFunc L f` (`aliased`);
* **hop B** (`AdceH`): `f₂` is `f₁` without the phis and statements whose results `f'` does not name and that no item left names
  (`dropDead`, a fixpoint): the aliased phis, the dead phis of the forwarding blocks `f'` lacks, and any other dead phi or statement;
  `AdceH` checks each is removable and named nowhere in `f₂`;
* **hop C** (`Collapse`): `f₃` is `f₂` with each `br`/`br_table` whose targets reach one block through empty blocks made a `jump` to
  it (`collapseAll?`, where `Collapse.termOk` accepts it and the block of `f'` it ends up in does not keep the branch);
* **hop D** (`Merge`): `f'` is `f₃` with blocks merged into their single predecessors and forwarding blocks removed.

Hops A and B are skipped when they change nothing (`f₂ = f`), hop A alone when there is no trivial phi (`f₁ = f`; `AdceH` checks
`hPre` of its input itself), hop C when no branch collapses (`f₃ = f₂`), so a pair `Merge` accepts is accepted without `hPre`; a pair
`TrivPhi` accepts is hops A and B with `f₂ = f'`.  The relation is `Rel.eqSub` (`FuncSim.trans_eqWith`).
-/

namespace Fe.Sonatina.Stage3.Place.CleanupX

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc)

/-! ## The functions between the hops (untrusted) -/

/-- `g` without the phis and the statements with results whose results `f'` does not name and that no item of `g` left names, to a
    fixpoint (`AdceNorm.keepFix`). -/
def dropDead (g f' : HFunc) : HFunc :=
  let fids : Steps.NatMap Unit := f'.idSet
  let lost (x : Nat) : Bool := (fids.find? x).isNone
  let candS (s : HStmt) : Bool := !s.dsts.isEmpty && s.dsts.all (lost ·.1)
  let cl : List (List Nat × List Nat) := g.blocks.flatMap fun b =>
    (b.phis.filterMap fun φ => if lost φ.dst then some ([φ.dst], φ.incoming.flatMap (·.1.ids)) else none) ++
    (b.body.filterMap fun s => if candS s then some (s.dsts.map (·.1), AdceNorm.usedIds s.inst.ops) else none)
  let cands : Steps.NatMap Unit := cl.foldl (fun m x => x.1.foldl (fun m d => m.insert d ()) m) .empty
  let base : Steps.NatMap Unit := (g.blocks.foldl (fun K b =>
      let K := AdceNorm.addC cands K (AdceNorm.usedIds b.term.ops)
      let K := b.phis.foldl (fun K φ =>
        if lost φ.dst then K else AdceNorm.addC cands K (φ.incoming.flatMap (·.1.ids))) K
      b.body.foldl (fun K s => if candS s then K else AdceNorm.addC cands K (AdceNorm.usedIds s.inst.ops)) K)
    (.empty, false)).1
  let K := AdceNorm.keepFix cands cl (cl.length + 1) base
  let gone (x : Nat) : Bool := (cands.find? x).isSome && (K.find? x).isNone
  { g with blocks := g.blocks.map fun b => { b with
      phis := b.phis.filter fun φ => !gone φ.dst
      body := b.body.filter fun s => !(s.dsts.any fun d => gone d.1) } }

/-- From the target `d`, the end of the chain of empty blocks of `g` (no phi, no statement, a `jump`), via block map `B`. -/
def chainEnd (B : Steps.NatMap HBlock) : Nat → Nat → Nat
  | 0, d => d
  | n + 1, d =>
    match B.find? d with
    | some r =>
      if r.phis.isEmpty && r.body.isEmpty then
        match r.term with
        | .base (.jump d₂) => chainEnd B n d₂
        | _ => d
      else d
    | none => d

/-- For each block a `jump` of `g` enters, the block that `jump` ends (the last one, if several do). -/
def jumpPreds (g : HFunc) : Steps.NatMap Nat :=
  g.blocks.foldl (fun m b => match b.term with
    | .base (.jump d) => m.insert d b.id
    | _ => m) .empty

/-- The block of `f'` that the block `b` of `g` ends up in: `b`, or, if `f'` lacks it, the block of `f'` the block jumping to it
    ends up in (`Merge` merges a block into the predecessor that jumps to it), via block map `B'`. -/
def imageIn (P : Steps.NatMap Nat) (B' : Steps.NatMap HBlock) : Nat → Nat → Option HBlock
  | 0, _ => none
  | n + 1, b =>
    match B'.find? b with
    | some b' => some b'
    | none => (P.find? b).bind (imageIn P B' n)

/-- `t'` is the branch `t` kept: a `br` on the same condition, or a `br_table` on the same scrutinee with the same case values. -/
def keepsBranch (t t' : HTerm) : Bool :=
  match t, t' with
  | .base (.br c _ _), .base (.br c' _ _) => c == c'
  | .base (.brTable s _ cs), .base (.brTable s' _ cs') => s == s' && cs.map (·.1) == cs'.map (·.1)
  | _, _ => false

/-- The block a branch of `b` collapses to: the end of its first target's chain, if `Collapse` accepts the collapse to it and the
    block of `f'` that `b` ends up in does not keep the branch. -/
def collapseTarget (B B' : Steps.NatMap HBlock) (n : Nat) (P : Steps.NatMap Nat) (b : HBlock) : Option Nat :=
  let x? : Option Nat := match b.term with
    | .base (.br _ nz _) => some (chainEnd B n nz)
    | .base (.brTable _ (some d₀) _) => some (chainEnd B n d₀)
    | _ => none
  x?.bind fun x =>
    if (imageIn P B' n b.id).any (fun b' => keepsBranch b.term b'.term) then none
    else if Collapse.termOkM B n b (.base (.jump x)) then some x else none

/-- `g` with the branches `collapseTarget` finds made jumps; `none` if it finds none (hop C is then skipped). -/
def collapseAll? (g f' : HFunc) : Option HFunc :=
  let P := jumpPreds g
  let B := Steps.NatMap.ofListBy (·.id) g.blocks
  let B' := Steps.NatMap.ofListBy (·.id) f'.blocks
  let n := g.blocks.length
  let ts := g.blocks.map (collapseTarget B B' n P)
  if ts.all Option.isNone then none
  else some { g with blocks := (g.blocks.zip ts).map fun (b, t) =>
    match t with
    | some x => { b with term := .base (.jump x) }
    | none => b }

/-- `f` with the trivial phis `L` aliased (hop A); `f` itself when there is none (hop A is then skipped). -/
def aliased (L : List (Nat × Operand)) (f : HFunc) : HFunc :=
  if L.isEmpty then f else ImmFold.mapFuncM L f

/-! ## The check -/

/-- Hops A and B: the trivial phis aliased (each located at its block's entry), then the dead phis and statements removed; nothing
    to check when they change nothing, and hop A skipped when there is no trivial phi. -/
def hopsAB (S : HSection) (f f₂ : HFunc) (L : List (Nat × Operand)) : Bool :=
  decide (f₂ = f) ||
    match L with
    | [] => AdceH.checkFunc S.module.structs S.module.globals f f₂
    | _ =>
      let Sc := DomScope.of f
      let bm := f.blockMap
      let pm := AliasGen.phiMap f
      let LM := Steps.NatMap.ofList L
      L.all (fun p => AliasGen.atEnterBM bm pm Sc.defs Sc.dom LM p.1 p.2) &&
        AdceH.checkFuncWithDom S.module.structs S.module.globals Sc.dom (ImmFold.mapFuncM L f) f₂ && hPreWith Sc.skel Sc.dom

/-- Same as `hopsAB`, reusing already-computed `f₁ = aliased L f` to avoid mapping `f` twice. -/
private def hopsABWith (S : HSection) (f f₁ f₂ : HFunc) (L : List (Nat × Operand)) : Bool :=
  decide (f₂ = f) ||
    match L with
    | [] => AdceH.checkFunc S.module.structs S.module.globals f f₂
    | _ =>
      let Sc := DomScope.of f
      let bm := f.blockMap
      let pm := AliasGen.phiMap f
      let LM := Steps.NatMap.ofList L
      L.all (fun p => AliasGen.atEnterBM bm pm Sc.defs Sc.dom LM p.1 p.2) &&
        AdceH.checkFuncWithDom S.module.structs S.module.globals Sc.dom f₁ f₂ && hPreWith Sc.skel Sc.dom

private theorem hopsABWith_eq (S : HSection) (f f₂ : HFunc) (L : List (Nat × Operand)) :
    hopsABWith S f (aliased L f) f₂ L = hopsAB S f f₂ L := by
  cases L <;> rfl

/-- `f'` is `f` with trivial phis substituted, dead phis and statements removed, branches to one block made jumps, blocks merged
    and forwarding blocks removed.  The hops are checked from the last: hop D is cheap and refuses most of what is refused,
    hops A and B (`hPre`, `AdceH`) cost the most. -/
def checkFunc (S : HSection) (f f' : HFunc) : Bool :=
  let L := TrivPhi.infer f f'
  let f₁ := aliased L f
  let f₂ := dropDead f₁ f'
  let c := collapseAll? f₂ f'
  checkMergeH (c.getD f₂) f' && c.all (Collapse.checkFunc f₂) && hopsABWith S f f₁ f₂ L

/-- `checkFunc` reads only `S.module.structs` and `S.module.globals`. -/
theorem checkFunc_congr {S₁ S₂ : HSection} (hs : S₁.module.structs = S₂.module.structs)
    (hg : S₁.module.globals = S₂.module.globals) (f f' : HFunc) :
    checkFunc S₁ f f' = checkFunc S₂ f f' := by
  unfold checkFunc hopsABWith
  rw [hs, hg]

/-! ## Soundness -/

theorem hopsAB_sound {S : HSection} {f f₂ : HFunc} {L : List (Nat × Operand)} (h : hopsAB S f f₂ L = true) (I : ExecutionEnv) :
    FuncSim (HLang S.ctx I) (Rel.eqSub (HLang S.ctx I)) f₂ f := by
  unfold hopsAB at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact FuncSim.refl (fundH S.ctx I) f₂
  cases L with
  | nil =>
    dsimp only at h
    exact AdceH.checkFunc_sound h S.ctx I rfl rfl
  | cons p L =>
    simp only [DomScope.hPreWith_of, DomScope.defs_of, DomScope.dom_of, ImmFold.mapFuncM_eq,
      Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hL, hA⟩, hP⟩ := h
    rw [AdceH.checkFuncWithDom_eq (ImmFold.dom_mapFunc _ _).symm] at hA
    exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang S.ctx I)) (E₂ := Rel.subEnv (HLang S.ctx I))
      (E₃ := Rel.subEnv (HLang S.ctx I)) (AdceH.checkFunc_sound hA S.ctx I rfl rfl)
      (AliasGen.enterSim hP fun v o hl => AliasGen.atEnter_of_BM hP (hL (v, o) (Steps.mem_of_lookup hl)))

theorem collapse_sound {f₂ : HFunc} {c₃ : Option HFunc} (h : c₃.all (Collapse.checkFunc f₂) = true) (c : H.Ctx)
    (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (c₃.getD f₂) f₂ := by
  cases c₃ with
  | none => exact FuncSim.refl (fundH c I) f₂
  | some f₃ =>
    dsimp only [Option.all, Option.getD] at h ⊢
    exact FuncSim.trans_eqWith (E₁ := Eq) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (Collapse.collapse_funcSim h c I) (FuncSim.refl (fundH c I) f₂)

/-- An accepted pair is a refinement: `f'` refines `f` at `Rel.eqSub`, in the context of the section. -/
theorem checkFunc_sound {S : HSection} {f f' : HFunc} (h : checkFunc S f f' = true) (I : ExecutionEnv) :
    FuncSim (HLang S.ctx I) (Rel.eqSub (HLang S.ctx I)) f' f := by
  dsimp only [checkFunc] at h
  rw [hopsABWith_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hD, hC⟩, hAB⟩ := h
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang S.ctx I)) (E₂ := Rel.subEnv (HLang S.ctx I))
    (E₃ := Rel.subEnv (HLang S.ctx I)) (mergeH_funcSim hD S.ctx I)
    (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang S.ctx I)) (E₂ := Rel.subEnv (HLang S.ctx I))
      (E₃ := Rel.subEnv (HLang S.ctx I)) (collapse_sound hC S.ctx I) (hopsAB_sound hAB I))

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its cleanup (`checkFunc`). -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool := PairStep.secCheckUpdateWith checkFunc S' pre

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool := PairStep.checkUpdateWith checkFunc h' init runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' :=
  PairStep.secCheckUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ hc I => checkFunc_sound hc I) h

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' :=
  PairStep.checkUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ _ hc I => checkFunc_sound hc I) he

/-! ## Why a pair is refused (a diagnostic) -/

/-- Why `checkFunc` refuses the pair: the first conjunct of `checkFunc` that refuses, with its checker's reason. -/
def whyFunc (S : HSection) (f f' : HFunc) : Option String :=
  let L := TrivPhi.infer f f'
  let f₁ := aliased L f
  let f₂ := dropDead f₁ f'
  let c := collapseAll? f₂ f'
  let f₃ := c.getD f₂
  let skipAB := decide (f₂ = f)
  if !checkMergeH f₃ f' then
    some s!"hop D: {((Merge.whyFunc f₃ f').map fun (c, d) => s!"{c} ({d})").getD ""}"
  else if !c.all (Collapse.checkFunc f₂) then
    some s!"hop C: {(Collapse.whyFunc f₂ f₃).getD ""}"
  else if !skipAB && !L.isEmpty && (let Sc := DomScope.of f; !L.all (fun p => AliasGen.atEnterB f Sc.defs Sc.dom L p.1 p.2)) then
    some "hop A: a trivial phi is not aliased to an operand located at its block's entry"
  else if !skipAB && !AdceH.checkFunc S.module.structs S.module.globals f₁ f₂ then
    some s!"hop B: {(AdceH.whyFunc S.module.structs S.module.globals f₁ f₂).getD ""}"
  else if !skipAB && !L.isEmpty && !hPre f then
    some s!"hop A: the input fails hPre: {((hWhy f).map fun (r, w) => s!"{r} ({w})").getD ""}"
  else none

/-- Why `secCheckUpdate S' pre` fails: the first function of `pre` that `S'` lacks or whose pair `whyFunc` refuses. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the step"
    | some f' => if decide (f' = f) then none else (whyFunc S' f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkUpdate h' init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map ("init", ·)) <|> ((whySec h'.runtime runtime).map ("runtime", ·))

end Fe.Sonatina.Stage3.Place.CleanupX
