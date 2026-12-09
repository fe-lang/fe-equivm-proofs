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

def extractOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .extractConst (.var u) j => some (v, u, j)
  | _, _ => none

def makesOf (f : HFunc) : List (Nat × List AggArg) :=
  f.blocks.flatMap fun b => b.body.filterMap fun s => match s.dsts, s.inst with
    | [(a, _)], .aggMake _ args => some (a, args)
    | _, _ => none

def lost (f₁ f₂ : HFunc) : List (Nat × Nat × Nat) :=
  let I₂ := f₂.idSet
  f₁.blocks.flatMap fun b => b.body.filterMap fun s => match extractOf s with
    | some (v, u, j) => if (I₂.find? v).isSome then none else some (v, u, j)
    | none => none

def srcOf (L : List (Nat × Operand)) (u : Nat) : Option Nat :=
  match L.lookup u with
  | some (.var a) => some a
  | some _ => none
  | none => some u

def fieldOf (M : List (Nat × List AggArg)) (a j : Nat) : Option Operand :=
  match M.lookup a with
  | some args => match args[j]? with
    | some (.op o) => some o
    | _ => none
  | none => none

def resolve (M : List (Nat × List AggArg)) (L : List (Nat × Operand)) (t : Nat × Nat × Nat) : Option (Nat × Operand) :=
  (srcOf L t.2.1).bind fun a => (fieldOf M a t.2.2).map fun om => (t.1, aliasOp L om)

def inferAux (M : List (Nat × List AggArg)) (lost : List (Nat × Nat × Nat)) :
    Nat → List (Nat × Operand) → List (Nat × Operand)
  | 0, L => L
  | n + 1, L =>
    let L' := lost.filterMap (resolve M L)
    if L' == L then L else inferAux M lost n L'

def aliases (f₁ f₂ : HFunc) : List (Nat × Operand) :=
  let l := lost f₁ f₂
  inferAux (makesOf f₁) l (l.length + 1) []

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

private def srcOfM (LM : Steps.NatMap Operand) (u : Nat) : Option Nat :=
  match LM.find? u with | some (.var a) => some a | some (.imm ..) => none | none => some u

private def fieldOfM (MM : Steps.NatMap (List AggArg)) (a j : Nat) : Option Operand :=
  match MM.find? a with | some args => (match args[j]? with | some (.op o) => some o | _ => none) | none => none

private def aliasOpM (LM : Steps.NatMap Operand) : Operand → Operand
  | .var x => (LM.find? x).getD (.var x)
  | .imm w n => .imm w n

private theorem srcOfM_eq (L : List (Nat × Operand)) (u : Nat) :
    srcOfM (Steps.NatMap.ofList L) u = srcOf L u := by
  simp only [srcOfM, srcOf, Steps.NatMap.find?_ofList]
  cases L.lookup u with
  | none => rfl
  | some o => cases o <;> rfl

private theorem fieldOfM_eq (M : List (Nat × List AggArg)) (a j : Nat) :
    fieldOfM (Steps.NatMap.ofList M) a j = fieldOf M a j := by
  simp only [fieldOfM, fieldOf, Steps.NatMap.find?_ofList]

private theorem aliasOpM_eq (L : List (Nat × Operand)) (o : Operand) :
    aliasOpM (Steps.NatMap.ofList L) o = aliasOp L o := by
  cases o <;> simp [aliasOpM, aliasOp, Steps.NatMap.find?_ofList]

def aliasWfWith (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (L : List (Nat × Operand)) : Bool :=
  let dm := f.defMap
  let MM := Steps.NatMap.ofList (makesOf f)
  let LM := Steps.NatMap.ofList L
  L.all fun p =>
    match dm.find? p.1 with
    | some (bid, idx, s) => match extractOf s with
      | some (v', u, j) => v' == p.1 &&
        (srcOfM LM u).any fun a => (fieldOfM MM a j).any fun om =>
          aliasOpM LM om == p.2 && useOk D T bid idx (.var a) && useOk D T bid idx om && useOk D T bid idx p.2
      | none => false
    | none => false

theorem aliasWfWith_sound {f : HFunc} {L : List (Nat × Operand)}
    (h : aliasWfWith f (Steps.defsOf f.skel) f.dom L = true) :
    aliasWf f L = true := by
  simp only [aliasWfWith, aliasWf, List.all_eq_true] at h ⊢
  intro p hp
  have hp' := h p hp
  cases hdm : f.defMap.find? p.1 with
  | none => rw [hdm] at hp'; cases hp'
  | some q =>
    obtain ⟨bid, idx, s⟩ := q
    rw [hdm] at hp'
    dsimp only at hp'
    obtain ⟨blk, hbm, hbid, hget, _⟩ := HFunc.defMap_mem hdm
    subst hbid
    unfold entryOk
    refine List.any_eq_true.mpr ⟨blk, hbm, List.any_eq_true.mpr ⟨(s, idx), List.mem_zipIdx_iff_getElem?.mpr hget, ?_⟩⟩
    cases hex : extractOf s with
    | none => rw [hex] at hp'; cases hp'
    | some t =>
      obtain ⟨v', u, j⟩ := t
      rw [hex] at hp'
      simpa only [srcOfM_eq, fieldOfM_eq, aliasOpM_eq] using hp'

def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  let L := aliases f₁ f₂
  if L.isEmpty then AdceH.checkFunc structs globals f₁ f₂
  else
    let S := DomScope.of f₁
    hPreWith S.skel S.dom && aliasWfWith f₁ S.defs S.dom L && AdceH.checkFunc structs globals (mapFunc L f₁) f₂

end Fe.Sonatina.Stage3.Place.AggAlias
