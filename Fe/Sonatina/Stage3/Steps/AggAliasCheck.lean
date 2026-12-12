import Fe.Sonatina.Cfg.AdceHCheck
import Fe.Sonatina.Stage3.Steps.ImmFoldCheck

/-!
# Lightweight `AggAlias` checker definitions

Pure executable definitions for `AggAlias.extractOf`, `makesOf`, `lost`, `aliases`,
`aliasWf`, `aliasWfWith`, and `checkFunc`, with no dependency on `H.Sem`, `EVMLean`, or
`Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.AggAlias

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.ImmFold

/-- `v = extract_value u j`, `u` a value. -/
def extractOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .extractConst (.var u) j => some (v, u, j)
  | _, _ => none

/-- The fields of each `a = agg.make T fields` of the function. -/
def makesOf (f : HFunc) : List (Nat × List AggArg) :=
  f.blocks.flatMap fun b => b.body.filterMap fun s => match s.dsts, s.inst with
    | [(a, _)], .aggMake _ args => some (a, args)
    | _, _ => none

/-- The set of value ids defined by `f` (parameters, phi results, statement results). -/
def defIdSet (f : HFunc) : Steps.NatMap Unit :=
  natSet (f.params.map (·.1) ++ f.blocks.flatMap fun b =>
    b.phis.map (·.dst) ++ b.body.flatMap fun s => s.dsts.map (·.1))

/-- The extracts of `f₁` whose value `f₂` no longer names: `(v, u, j)` for `v = extract_value u j`. -/
def lost (f₁ f₂ : HFunc) : List (Nat × Nat × Nat) :=
  let I₂ := f₂.idSet
  f₁.blocks.flatMap fun b => b.body.filterMap fun s => match extractOf s with
    | some (v, u, j) => if (I₂.find? v).isSome then none else some (v, u, j)
    | none => none

/-- The make an extract of `u` reads: `u` itself, or the value `u` has the alias of. -/
def srcOf (L : List (Nat × Operand)) (u : Nat) : Option Nat :=
  match L.lookup u with
  | some (.var a) => some a
  | some _ => none
  | none => some u

/-- The field `j` of the make `a`, if it is an operand. -/
def fieldOf (M : List (Nat × List AggArg)) (a j : Nat) : Option Operand :=
  match M.lookup a with
  | some args => match args[j]? with
    | some (.op o) => some o
    | _ => none
  | none => none

/-- The alias of the lost extract `(v, u, j)` under the aliases `L` so far: the field operand, followed through `L`. -/
def resolve (M : List (Nat × List AggArg)) (L : List (Nat × Operand)) (t : Nat × Nat × Nat) : Option (Nat × Operand) :=
  (srcOf L t.2.1).bind fun a => (fieldOf M a t.2.2).map fun om => (t.1, aliasOp L om)

/-- Rounds of `resolve` until the aliases stop changing, at most `n`. -/
def inferAux (M : List (Nat × List AggArg)) (lost : List (Nat × Nat × Nat)) :
    Nat → List (Nat × Operand) → List (Nat × Operand)
  | 0, L => L
  | n + 1, L =>
    let L' := lost.filterMap (resolve M L)
    if L' == L then L else inferAux M lost n L'

/-- `srcOf` looking up aliases in a `NatMap` (`srcOfM_eq`). -/
def srcOfM (LM : Steps.NatMap Operand) (u : Nat) : Option Nat :=
  match LM.find? u with | some (.var a) => some a | some (.imm ..) => none | none => some u

/-- `fieldOf` looking up makes in a `NatMap` (`fieldOfM_eq`). -/
def fieldOfM (MM : Steps.NatMap (List AggArg)) (a j : Nat) : Option Operand :=
  match MM.find? a with | some args => (match args[j]? with | some (.op o) => some o | _ => none) | none => none

theorem srcOfM_eq (L : List (Nat × Operand)) (u : Nat) :
    srcOfM (Steps.NatMap.ofList L) u = srcOf L u := by
  simp only [srcOfM, srcOf, Steps.NatMap.find?_ofList]
  cases L.lookup u with
  | none => rfl
  | some o => cases o <;> rfl

theorem fieldOfM_eq (M : List (Nat × List AggArg)) (a j : Nat) :
    fieldOfM (Steps.NatMap.ofList M) a j = fieldOf M a j := by
  simp only [fieldOfM, fieldOf, Steps.NatMap.find?_ofList]

/-- `resolve` using precomputed `NatMap`s for `M` and `L`. -/
def resolveM (MM : Steps.NatMap (List AggArg)) (LM : Steps.NatMap Operand) (t : Nat × Nat × Nat) :
    Option (Nat × Operand) :=
  (srcOfM LM t.2.1).bind fun a => (fieldOfM MM a t.2.2).map fun om => (t.1, aliasOpM LM om)

/-- Rounds of `resolveM` using `NatMap` lookups until the aliases stop changing. -/
def inferAuxM (MM : Steps.NatMap (List AggArg)) (lost : List (Nat × Nat × Nat)) :
    Nat → List (Nat × Operand) → List (Nat × Operand)
  | 0, L => L
  | n + 1, L =>
    let LM := Steps.NatMap.ofList L
    let L' := lost.filterMap (resolveM MM LM)
    if L' == L then L else inferAuxM MM lost n L'

/-- The aliases of the extracts `f₂` lost. -/
def aliases (f₁ f₂ : HFunc) : List (Nat × Operand) :=
  let l := lost f₁ f₂
  inferAuxM (Steps.NatMap.ofList (makesOf f₁)) l (l.length + 1) []

/-- `v ↦ o` is an entry of `L` the proof can use: `v = extract_value u j` is a statement of `f`; `u` is the make `a`, or has the
    alias `.var a`; the field `j` of `a` is the operand `om`, whose alias is `o`; and `a`, `om` and `o` are in scope at the
    extract. -/
def entryOk (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (M : List (Nat × List AggArg)) (L : List (Nat × Operand))
    (v : Nat) (o : Operand) : Bool :=
  f.blocks.any fun b => b.body.zipIdx.any fun p => match extractOf p.1 with
    | some (v', u, j) => v' == v && (srcOf L u).any fun a => (fieldOf M a j).any fun om =>
        aliasOp L om == o && useOk D T b.id p.2 (.var a) && useOk D T b.id p.2 om && useOk D T b.id p.2 o
    | none => false

def aliasWf (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  let D := Steps.defsOf f.skel
  let T := f.dom
  let M := makesOf f
  L.all fun p => entryOk f D T M L p.1 p.2

/-- `entryOk` for a single `(v, o)` using precomputed `defMap`, `makes` map, and `L` map (`entryOk_of_entryOkM`). -/
def entryOkM (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (MM : Steps.NatMap (List AggArg)) (LM : Steps.NatMap Operand) (v : Nat) (o : Operand) : Bool :=
  match dm.find? v with
  | some (bid, idx, s) => match extractOf s with
    | some (v', u, j) => v' == v &&
      (srcOfM LM u).any fun a => (fieldOfM MM a j).any fun om =>
        aliasOpM LM om == o && useOk D T bid idx (.var a) && useOk D T bid idx om && useOk D T bid idx o
    | none => false
  | none => false

theorem entryOk_of_entryOkM {f : HFunc} {D : Steps.NatMap Steps.Def} {T : Steps.DomTree} {L : List (Nat × Operand)}
    {v : Nat} {o : Operand}
    (h : entryOkM f.defMap D T (Steps.NatMap.ofList (makesOf f)) (Steps.NatMap.ofList L) v o = true) :
    entryOk f D T (makesOf f) L v o = true := by
  unfold entryOkM at h
  cases hdm : f.defMap.find? v with
  | none => rw [hdm] at h; cases h
  | some q =>
    obtain ⟨bid, idx, s⟩ := q
    rw [hdm] at h
    dsimp only at h
    obtain ⟨blk, hbm, hbid, hget, _⟩ := HFunc.defMap_mem hdm
    subst hbid
    unfold entryOk
    refine List.any_eq_true.mpr ⟨blk, hbm, List.any_eq_true.mpr ⟨(s, idx), List.mem_zipIdx_iff_getElem?.mpr hget, ?_⟩⟩
    cases hex : extractOf s with
    | none => rw [hex] at h; cases h
    | some t =>
      obtain ⟨v', u, j⟩ := t
      rw [hex] at h
      simpa only [srcOfM_eq, fieldOfM_eq, aliasOpM_eq] using h

def aliasWfWith (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (L : List (Nat × Operand)) : Bool :=
  let dm := f.defMap
  let MM := Steps.NatMap.ofList (makesOf f)
  let LM := Steps.NatMap.ofList L
  L.all fun p => entryOkM dm D T MM LM p.1 p.2

theorem aliasWfWith_sound {f : HFunc} {L : List (Nat × Operand)}
    (h : aliasWfWith f (Steps.defsOf f.skel) f.dom L = true) :
    aliasWf f L = true := by
  simp only [aliasWfWith, aliasWf, List.all_eq_true] at h ⊢
  intro p hp
  exact entryOk_of_entryOkM (h p hp)

/-- Quick rejection test: `f₂` defines a phi or statement id that `f₁` lacks (so pure deletion + aliasing cannot reach `f₂`). -/
def hasNewIds (f₁ f₂ : HFunc) : Bool :=
  let I₁ := defIdSet f₁
  f₂.blocks.any fun b =>
    b.phis.any (fun φ => (I₁.find? φ.dst).isNone) ||
    b.body.any (fun s => s.dsts.any fun d => (I₁.find? d.1).isNone)

/-- `f₂` is `f₁` with the extracts it lost substituted by their field operands (hop A) and the dead statements removed
    (hop B). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  if f₂.name != f₁.name || f₂.blocks.length != f₁.blocks.length || hasNewIds f₁ f₂ then false else
  let L := aliases f₁ f₂
  if L.isEmpty then AdceH.checkFunc structs globals f₁ f₂
  else
    let S := DomScope.of f₁
    hPreWith S.skel S.dom && aliasWfWith f₁ S.defs S.dom L &&
      AdceH.checkFuncNoPre structs globals (mapFuncM L f₁) f₂

/-- Witness-passing `AggAlias` check reusing a single `DomScope.of f₁` across `hPre`, `aliasWfWith`, and `AdceH`. -/
def checkWitness (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc)
    (L : List (Nat × Operand)) : Bool :=
  if L.isEmpty then AdceH.checkFunc structs globals f₁ f₂
  else
    let S := DomScope.of f₁
    hPreWith S.skel S.dom && aliasWfWith f₁ S.defs S.dom L &&
      AdceH.checkFuncNoPre structs globals (mapFuncM L f₁) f₂

/-- Same as `checkWitness`, verifying an explicit dominator tree `T` instead of computing `f₁.dom`. -/
def checkWitnessWithDom (structs : List (String × List Ty)) (globals : List HGlobal) (T : Steps.DomTree)
    (f₁ f₂ : HFunc) (L : List (Nat × Operand)) : Bool :=
  if L.isEmpty then AdceH.checkFuncWithDom structs globals T f₁ f₂
  else
    let S := DomScope.ofWithDom f₁ T
    hPreWith S.skel S.dom && aliasWfWith f₁ S.defs S.dom L &&
      AdceH.checkFuncNoPre structs globals (mapFuncM L f₁) f₂

end Fe.Sonatina.Stage3.Place.AggAlias
