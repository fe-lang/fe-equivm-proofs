import Fe.Sonatina.Stage3.Steps.TrivPhiCheck
import Fe.Sonatina.Stage3.Steps.MergeCheck
import Fe.Sonatina.Cfg.AdceNormCheck

/-!
# Pure executable checker definitions for `CleanupX`

Split from `Fe/Sonatina/Stage3/Steps/CleanupX.lean` so kernel leaf modules can run
`CleanupX.checkWitness` and `CleanupX.checkFunc` without importing `H.Sem`, `EVMLean`,
or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.CleanupX

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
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

/-- `collapseTarget` allowing dominating value-typed conditions/keys (`Collapse.termOkDomM`). -/
def collapseTargetDom (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (tys : Steps.NatMap Ty)
    (B B' : Steps.NatMap HBlock) (n : Nat) (P : Steps.NatMap Nat) (b : HBlock) : Option Nat :=
  let x? : Option Nat := match b.term with
    | .base (.br _ nz _) => some (chainEnd B n nz)
    | .base (.brTable _ (some d₀) _) => some (chainEnd B n d₀)
    | _ => none
  x?.bind fun x =>
    if (imageIn P B' n b.id).any (fun b' => keepsBranch b.term b'.term) then none
    else if Collapse.termOkDomM D T tys B n b (.base (.jump x)) then some x else none

/-- `collapseAll?` allowing dominating value-typed conditions/keys (`Collapse.termOkDomM`). -/
def collapseAllDom? (g f' : HFunc) : Option HFunc :=
  let sk := g.skel
  let T := g.dom
  let D := Steps.defsOf sk
  let tys := g.tyMap
  let P := jumpPreds g
  let B := Steps.NatMap.ofListBy (·.id) g.blocks
  let B' := Steps.NatMap.ofListBy (·.id) f'.blocks
  let n := g.blocks.length
  let ts := g.blocks.map (collapseTargetDom D T tys B B' n P)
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
        AdceH.checkFuncNoPre S.module.structs S.module.globals (ImmFold.mapFuncM L f) f₂ && hPreWith Sc.skel Sc.dom

/-- Same as `hopsAB`, reusing already-computed `f₁ = aliased L f` to avoid mapping `f` twice. -/
def hopsABWith (S : HSection) (f f₁ f₂ : HFunc) (L : List (Nat × Operand)) : Bool :=
  decide (f₂ = f) ||
    match L with
    | [] => AdceH.checkFunc S.module.structs S.module.globals f f₂
    | _ =>
      let Sc := DomScope.of f
      let bm := f.blockMap
      let pm := AliasGen.phiMap f
      let LM := Steps.NatMap.ofList L
      L.all (fun p => AliasGen.atEnterBM bm pm Sc.defs Sc.dom LM p.1 p.2) &&
        AdceH.checkFuncNoPre S.module.structs S.module.globals f₁ f₂ && hPreWith Sc.skel Sc.dom

theorem hopsABWith_eq (S : HSection) (f f₂ : HFunc) (L : List (Nat × Operand)) :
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
  ((checkMergeH (c.getD f₂) f' && c.all (Collapse.checkFunc f₂)) ||
    match collapseAllDom? f₂ f' with
    | some f₃ => checkMergeH f₃ f' && Collapse.checkFuncDom f₂ f₃
    | none => false) &&
  hopsABWith S f f₁ f₂ L

/-- `checkFunc` reads only `S.module.structs` and `S.module.globals`. -/
theorem checkFunc_congr {S₁ S₂ : HSection} (hs : S₁.module.structs = S₂.module.structs)
    (hg : S₁.module.globals = S₂.module.globals) (f f' : HFunc) :
    checkFunc S₁ f f' = checkFunc S₂ f f' := by
  unfold checkFunc hopsABWith
  rw [hs, hg]

/-- Witness-passing `CleanupX` check: takes precomputed trivial-phi aliases `L` and intermediate
    functions `f₂` (after hops A+B) and `f₃` (after hop C), skipping `TrivPhi.infer`, `dropDead`,
    and `collapseAll?` in the kernel. -/
def checkWitness (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc)
    (L : List (Nat × Operand)) (f₂ f₃ : HFunc) : Bool :=
  checkMergeH f₃ f' &&
    (decide (f₃ = f₂) || Collapse.checkFunc f₂ f₃ || Collapse.checkFuncDom f₂ f₃) &&
    hopsAB ⟨⟨structs, [], none, globals⟩, "", []⟩ f f₂ L

/-- `hopsAB` reusing a supplied witness dominator tree `T` for `f`. -/
def hopsABWithDom (S : HSection) (T : Steps.DomTree) (f f₂ : HFunc) (L : List (Nat × Operand)) : Bool :=
  decide (f₂ = f) ||
    match L with
    | [] => AdceH.checkFuncWithDom S.module.structs S.module.globals T f f₂
    | _ =>
      let sk := f.skel
      let defs := Steps.defsOf sk
      let bm := f.blockMap
      let pm := AliasGen.phiMap f
      let LM := Steps.NatMap.ofList L
      L.all (fun p => AliasGen.atEnterBM bm pm defs T LM p.1 p.2) &&
        AdceH.checkFuncNoPre S.module.structs S.module.globals (ImmFold.mapFuncM L f) f₂ && hPreWith sk T

/-- Witness-passing `CleanupX` check with a precomputed dominator tree `T` for `f`. -/
def checkWitnessWithDom (structs : List (String × List Ty)) (globals : List HGlobal)
    (T : Steps.DomTree) (f f' : HFunc) (L : List (Nat × Operand)) (f₂ f₃ : HFunc) : Bool :=
  checkMergeH f₃ f' &&
    (decide (f₃ = f₂) || Collapse.checkFunc f₂ f₃ || Collapse.checkFuncDomWith T f₂ f₃) &&
    hopsABWithDom ⟨⟨structs, [], none, globals⟩, "", []⟩ T f f₂ L

end Fe.Sonatina.Stage3.Place.CleanupX
