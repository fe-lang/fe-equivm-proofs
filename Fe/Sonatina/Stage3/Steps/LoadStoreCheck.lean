import Fe.Sonatina.H.Layout
import Fe.Sonatina.Cfg.AdceNormCheck
import Fe.Sonatina.Stage3.Steps.LsDead
import Fe.Sonatina.Stage3.Steps.LsCover
import Fe.Sonatina.Stage3.Steps.StoFwd
import Fe.Sonatina.Stage3.Steps.StoDead
import Fe.Sonatina.Stage3.Steps.MemFwd

/-!
# Lightweight `LoadStore` checker definitions

Pure executable definitions for `LoadStore.locatedB`, intermediate stage functions, and
`LoadStore.checkFunc`, with no dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.LoadStore

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Stage3.Place.LsPlan Fe.Sonatina.Stage3.Place.LsDead
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc mapFuncM mapFuncM_eq)

/-- `locatedB` using precomputed `defMap`, `defs`, and `domTree` with O(1) `useOkE`. -/
def locatedBM (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (L : List (Nat × Operand)) : Bool :=
  L.all fun p => match dm.find? p.1 with
    | some (b, k, _) => Steps.useOkE D T b k p.2
    | none => false

/-- Each entry of `L` is the result of a statement of `f`, and its value, if it is one, is in scope there. -/
def locatedB (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  let F := f.skel
  locatedBM f.defMap (Steps.defsOf F) (Steps.domTree F) L

/-! ## The functions between the hops (untrusted) -/

/-- The memory loads of `f` that `f'` lacks and an earlier load of the same address forwards, from the claims of
    `MemFwd.memHint`, with the values. -/
def memOfPair (f f' : HFunc) : List (Nat × Operand) := MemFwd.fwdList f f' (MemFwd.memHint f)

/-- After hop 0m. -/
def stage0m (f f' : HFunc) : HFunc := mapFunc (memOfPair f f') f

/-- The storage loads of the function after hop 0m that `f'` lacks and an earlier store or load forwards, from the claims of
    `StoFwd.stoHint`, with the values. -/
def stoOfPair (f f' : HFunc) : List (Nat × Operand) :=
  StoFwd.fwdList true (stage0m f f') f' (StoFwd.stoHint true (stage0m f f'))

/-- After hop 0. -/
def stage0 (f f' : HFunc) : HFunc := mapFunc (stoOfPair f f') (stage0m f f')

/-- The memory loads of the function after hop 0 that `f'` lacks and the scan forwards, with the values, chains resolved. -/
def fwdOfPair (structs : List (String × List Ty)) (f f' : HFunc) : List (Nat × Operand) :=
  StoFwd.resolve (fwdList structs (stage0 f f') f')

/-- After hops 1 and 2, from the function `g` after hop 0, with the forwarded memory loads `L` and the loads `Ls` the hops
    before forward. -/
def stage2With (L Ls : List (Nat × Operand)) (g : HFunc) : HFunc := dropDefs (L ++ Ls) (mapFuncM L g)

/-- After hops 0m to 2b. -/
def stage2b (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  LsCover.dropCov structs (stage2With (fwdOfPair structs f f') (stoOfPair f f' ++ memOfPair f f') (stage0 f f')) f'

/-- After hops 0m to 2c. -/
def stage2 (structs : List (String × List Ty)) (f f' : HFunc) : HFunc := StoDead.dropSto (stage2b structs f f') f'

/-- The values of the write-only roots of the function after hop 2c. -/
def deadOf (structs : List (String × List Ty)) (f f' : HFunc) : List Nat := deadVals structs (stage2 structs f f') f'

/-- After hop 3. -/
def stage3 (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  dropStores (deadOf structs f f') (stage2 structs f f') f'

theorem stage2_name (structs : List (String × List Ty)) (f f' : HFunc) : (stage2 structs f f').name = f.name := by
  simp only [stage2, StoDead.dropSto_name, stage2b, LsCover.dropCov_name, stage2With, dropDefs_name, mapFuncM_eq]
  rfl

theorem stage3_name (structs : List (String × List Ty)) (f f' : HFunc) : (stage3 structs f f').name = f.name := by
  rw [stage3, dropStores_name, stage2_name]

/-! ## The check -/

/-- `checkFunc` with the private roots `P` of the function after hop 0 and the facts `R` claimed at the entry of each of its
    blocks (each found once: `availHint` is the costly part of the planner).  Sound when `P` is `privRoots` of that function,
    as `checkFunc` passes it. -/
def checkFuncFrom (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) (P : Steps.NatMap Unit)
    (R : Entry) : Bool :=
  let RM := MemFwd.memHint f
  let Lm := MemFwd.fwdList f f' RM
  let f₀ := mapFuncM Lm f
  let RS := StoFwd.stoHint true f₀
  let Ls := StoFwd.fwdList true f₀ f' RS
  let g := mapFuncM Ls f₀
  let L := StoFwd.resolve (fwdListFrom structs g f' P R)
  let f₁ := stage2With L (Ls ++ Lm) g
  let f₂ := LsCover.dropCov structs f₁ f'
  let f₂s := StoDead.dropSto f₂ f'
  let D := deadVals structs f₂s f'
  let f₃ := dropStores D f₂s f'
  hPre f && MemFwd.hintOk f RM && locatedB f Lm && hPre f₀ && StoFwd.hintOk true f₀ RS && locatedB f₀ Ls && hPre g &&
    hintOk structs g P R && locatedB g L && Cfg.AdceH.checkFunc structs globals (mapFuncM L g) f₁ &&
    LsCover.covOk structs f₁ f₂ && StoDead.deadOk f₂ f₂s && deadOk structs D f₂s f₃ &&
    Cfg.AdceNorm.checkFunc structs globals f₃ f'

/-- `f'` is `f` with memory loads merged with an earlier load of the same address aliased (hop 0m), forwarded storage loads
    aliased (0), forwarded memory loads aliased (1), all three removed (2), then overwritten `memzero`s (2b), then overwritten
    storage stores (2c), then dead stores (3), then dead code (4); the facts claimed at the entry of each block are inductive. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  let S := DomScope.of f
  let RM := MemFwd.memHintWith f S
  let Lm := MemFwd.fwdList f f' RM
  let f₀ := if Lm.isEmpty then f else mapFuncM Lm f
  let S₀ := if Lm.isEmpty then S else DomScope.ofWithDom f₀ S.dom
  let RS := StoFwd.stoHintWith true f₀ S₀
  let Ls := StoFwd.fwdList true f₀ f' RS
  let g := if Ls.isEmpty then f₀ else mapFuncM Ls f₀
  let Sg := if Ls.isEmpty then S₀ else DomScope.ofWithDom g S.dom
  let dmG := g.defMap
  let P := privRootsM structs dmG g
  let R := availHintFast g Sg (accessM structs dmG) (rootOfM structs dmG) (inPriv P)
  let L := StoFwd.resolve (fwdListFrom structs g f' P R)
  let f₁ := stage2With L (Ls ++ Lm) g
  let f₂ := LsCover.dropCov structs f₁ f'
  let f₂s := StoDead.dropSto f₂ f'
  let D := deadVals structs f₂s f'
  let f₃ := dropStores D f₂s f'
  if !Cfg.AdceNorm.checkFunc structs globals f₃ f' then false
  else
    let hop0m := Lm.isEmpty || (hPreWith S.skel S.dom && MemFwd.hintOkWith f S.defs S.dom RM &&
      locatedBM f.defMap S.defs S.dom Lm)
    let hop0 := Ls.isEmpty || (hPreWith S₀.skel S₀.dom && StoFwd.hintOkWith true f₀ S₀.defs S₀.dom RS &&
      locatedBM f₀.defMap S₀.defs S₀.dom Ls)
    let hop1 := L.isEmpty || (hPreWith Sg.skel Sg.dom && hintOkM structs g dmG Sg.defs Sg.dom P R &&
      locatedBM dmG Sg.defs Sg.dom L)
    let hop2 := (L.isEmpty && Ls.isEmpty && Lm.isEmpty) ||
      Cfg.AdceH.checkFuncWithDom structs globals S.dom (mapFuncM L g) f₁
    let hop2b := decide (f₂ = f₁) || LsCover.covOk structs f₁ f₂
    let hop2c := decide (f₂s = f₂) || StoDead.deadOk f₂ f₂s
    let hop3 := D.isEmpty || deadOk structs D f₂s f₃
    hop0m && hop0 && hop1 && hop2 && hop2b && hop2c && hop3

/-- Witness-verified `LoadStore` check: verifies precomputed entry-fact hints `(RM, RS, R)` and
    optional `AdceNorm` dominator trees `doms3`, skipping `MemFwd.memHintWith`, `StoFwd.stoHintWith`,
    and `MemAvail.availHintFast` fixpoint iterations in the kernel (`LoadStore.checkWitness_sound`). -/
def checkWitness (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc)
    (RM : MemFwd.Entry) (RS : StoFwd.Entry) (R : Entry) (doms3 : List Steps.DomTree := []) : Bool :=
  let Lm := MemFwd.fwdList f f' RM
  let f₀ := if Lm.isEmpty then f else mapFuncM Lm f
  let hasSto := StoFwd.hasStoLoad f₀
  let tys₀ := if hasSto then f₀.tyMap else .empty
  let K₀ := if hasSto then StoFwd.classFixM tys₀ f₀ (f₀.blocks.foldl (fun n b => n + b.body.length) 1) .empty else .empty
  let Ls := if hasSto then StoFwd.resolve ((StoFwd.fwdListBK true f₀ f' tys₀ K₀ RS).map fun p => (p.1, p.2.1)) else []
  let g := if Ls.isEmpty then f₀ else mapFuncM Ls f₀
  let dmG := g.defMap
  let P := privRootsM structs dmG g
  let L := StoFwd.resolve (fwdListFrom structs g f' P R)
  let f₁ := stage2With L (Ls ++ Lm) g
  let f₂ := LsCover.dropCov structs f₁ f'
  let f₂s := StoDead.dropSto f₂ f'
  let D := deadVals structs f₂s f'
  let f₃ := dropStores D f₂s f'
  let okAdce := if doms3.isEmpty then Cfg.AdceNorm.checkFunc structs globals f₃ f'
    else Cfg.AdceNorm.checkFuncWithDom structs globals doms3 f₃ f'
  if !okAdce then false
  else if Lm.isEmpty && Ls.isEmpty && L.isEmpty then
    let hop2b := decide (f₂ = f₁) || LsCover.covOk structs f₁ f₂
    let hop2c := decide (f₂s = f₂) || StoDead.deadOk f₂ f₂s
    let hop3 := D.isEmpty || deadOk structs D f₂s f₃
    hop2b && hop2c && hop3
  else
    let S := DomScope.of f
    let S₀ := if Lm.isEmpty then S else DomScope.ofWithDom f₀ S.dom
    let Sg := if Ls.isEmpty then S₀ else DomScope.ofWithDom g S.dom
    let hop0m := Lm.isEmpty || (hPreWith S.skel S.dom && MemFwd.hintOkWith f S.defs S.dom RM &&
      locatedBM f.defMap S.defs S.dom Lm)
    let hop0 := Ls.isEmpty || (hPreWith S₀.skel S₀.dom && StoFwd.hintOkWithK true f₀ tys₀ K₀ S₀.defs S₀.dom RS &&
      locatedBM f₀.defMap S₀.defs S₀.dom Ls)
    let hop1 := L.isEmpty || (hPreWith Sg.skel Sg.dom && hintOkM structs g dmG Sg.defs Sg.dom P R &&
      locatedBM dmG Sg.defs Sg.dom L)
    let hop2 := Cfg.AdceH.checkFuncWithDom structs globals S.dom (mapFuncM L g) f₁
    let hop2b := decide (f₂ = f₁) || LsCover.covOk structs f₁ f₂
    let hop2c := decide (f₂s = f₂) || StoDead.deadOk f₂ f₂s
    let hop3 := D.isEmpty || deadOk structs D f₂s f₃
    hop0m && hop0 && hop1 && hop2 && hop2b && hop2c && hop3

/-- Offline witness planner for `LoadStore.checkWitness`: computes minimal `(RM, RS, R)` and the
    post-hop-3 function `f₃` (for optional `AdceNorm` `DomTree` collection). -/
def planWitness (structs : List (String × List Ty)) (f f' : HFunc) :
    MemFwd.Entry × StoFwd.Entry × Entry × HFunc :=
  let S := DomScope.of f
  let RM0 := (MemFwd.memHintWith f S).filter (!·.2.isEmpty)
  let Lm := MemFwd.fwdList f f' RM0
  let RM := if Lm.isEmpty || MemFwd.fwdList f f' [] == Lm then [] else RM0
  let f₀ := if Lm.isEmpty then f else mapFuncM Lm f
  let S₀ := if Lm.isEmpty then S else DomScope.ofWithDom f₀ S.dom
  let RS0 := (StoFwd.stoHintWith true f₀ S₀).filter (!·.2.isEmpty)
  let Ls := StoFwd.fwdList true f₀ f' RS0
  let RS := if Ls.isEmpty || StoFwd.fwdList true f₀ f' [] == Ls then [] else RS0
  let g := if Ls.isEmpty then f₀ else mapFuncM Ls f₀
  let Sg := if Ls.isEmpty then S₀ else DomScope.ofWithDom g S.dom
  let dmG := g.defMap
  let P := privRootsM structs dmG g
  let R0 := (availHintFast g Sg (accessM structs dmG) (rootOfM structs dmG) (inPriv P)).filter (!·.2.isEmpty)
  let L := StoFwd.resolve (fwdListFrom structs g f' P R0)
  let R := if L.isEmpty || StoFwd.resolve (fwdListFrom structs g f' P []) == L then [] else R0
  let f₁ := stage2With L (Ls ++ Lm) g
  let f₂ := LsCover.dropCov structs f₁ f'
  let f₂s := StoDead.dropSto f₂ f'
  let D := deadVals structs f₂s f'
  let f₃ := dropStores D f₂s f'
  (RM, RS, R, f₃)

end Fe.Sonatina.Stage3.Place.LoadStore
