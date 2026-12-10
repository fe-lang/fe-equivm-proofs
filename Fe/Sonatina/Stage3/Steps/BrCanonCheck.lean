import Fe.Sonatina.H.Layout
import Fe.Sonatina.H.Skel
import Fe.Sonatina.Steps.NatMap

/-!
# `branch_canonicalize` pure executable checker (`BrCanon.lean` split)

Pure executable definitions for `BrCanon.checkFunc`, `BrCanon.secCheckUpdate`, and
`BrCanon.checkUpdate`, split out from `BrCanon.lean` so `GroupCheck` does not import `H.Sem`,
`EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.BrCanon

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The sites -/

/-- A type of 256 bits: an integer of 256 bits or a pointer. -/
def word256 : Ty → Bool
  | .int 256 => true
  | .ptr _ => true
  | _ => false

/-- `c = ne x y; br c nz z` and `c' = eq x y; br c' z nz`, `c` not named in the output, `c'` not named in the input. -/
def neEq (ids ids' : List Nat) (b b' : HBlock) : Bool :=
  match b.term, b'.term, b.body.reverse, b'.body.reverse with
  | .base (.br (.var c) nz z), .base (.br (.var c₂) nz' z'),
    ⟨[(c₁, .int 1)], .base (.cmp .ne x y)⟩ :: pre, ⟨[(c₃, .int 1)], .base (.cmp .eq x' y')⟩ :: pre' =>
    c₁ == c && c₂ == c₃ && nz' == z && z' == nz && decide (x = x') && decide (y = y') && decide (pre = pre') &&
      !(ids'.contains c) && !(ids.contains c₃)
  | _, _, _, _ => false

/-- `c = ne x 0.i256; br c nz z` and `c' = is_zero x; br c' z nz`, `x` declared at 256 bits. -/
def neZero (ids ids' : List Nat) (decls : List (Nat × Ty)) (b b' : HBlock) : Bool :=
  match b.term, b'.term, b.body.reverse, b'.body.reverse with
  | .base (.br (.var c) nz z), .base (.br (.var c₂) nz' z'),
    ⟨[(c₁, .int 1)], .base (.cmp .ne (.var x) (.imm 256 0))⟩ :: pre,
    ⟨[(c₃, .int 1)], .base (.isZero (.var x'))⟩ :: pre' =>
    c₁ == c && c₂ == c₃ && nz' == z && z' == nz && x == x' && decide (pre = pre') &&
      !(ids'.contains c) && !(ids.contains c₃) && (decls.lookup x).any word256
  | _, _, _, _ => false

/-- `c = eq x 1.i1; br c nz z` and `br x nz z`, `x` declared at `i1`. -/
def eqOne (ids' : List Nat) (decls : List (Nat × Ty)) (b b' : HBlock) : Bool :=
  match b.term, b'.term, b.body.reverse with
  | .base (.br (.var c) nz z), .base (.br (.var x') nz' z'),
    ⟨[(c₁, .int 1)], .base (.cmp .eq (.var x) (.imm 1 1))⟩ :: pre =>
    c₁ == c && x == x' && nz' == nz && z' == z && decide (b'.body = pre.reverse) && !(ids'.contains c) &&
      decide (decls.lookup x = some (.int 1))
  | _, _, _ => false

/-- The block `b'` is the block `b`, or one of the three sites, with the same id and phis.  `ids` and `ids'` are the ids of the
    input and of the output, `decls` the declarations of the output. -/
def blockOk (ids ids' : List Nat) (decls : List (Nat × Ty)) (b b' : HBlock) : Bool :=
  decide (b' = b) ||
    (b'.id == b.id && decide (b'.phis = b.phis) && (neEq ids ids' b b' || neZero ids ids' decls b b' || eqOne ids' decls b b'))

def blocksOk (ids ids' : List Nat) (decls : List (Nat × Ty)) : List HBlock → List HBlock → Bool
  | [], [] => true
  | b :: bs, b' :: bs' => blockOk ids ids' decls b b' && blocksOk ids ids' decls bs bs'
  | _, _ => false

def neEqM (ids ids' : Steps.NatMap Unit) (b b' : HBlock) : Bool :=
  match b.term, b'.term, b.body.reverse, b'.body.reverse with
  | .base (.br (.var c) nz z), .base (.br (.var c₂) nz' z'),
    ⟨[(c₁, .int 1)], .base (.cmp .ne x y)⟩ :: pre, ⟨[(c₃, .int 1)], .base (.cmp .eq x' y')⟩ :: pre' =>
    c₁ == c && c₂ == c₃ && nz' == z && z' == nz && decide (x = x') && decide (y = y') && decide (pre = pre') &&
      (ids'.find? c).isNone && (ids.find? c₃).isNone
  | _, _, _, _ => false

theorem neEqM_eq (f f' : HFunc) (b b' : HBlock) : neEqM f.idSet f'.idSet b b' = neEq f.ids f'.ids b b' := by
  simp only [neEqM, neEq, HFunc.not_in_idSet]

def neZeroM (ids ids' : Steps.NatMap Unit) (tys : Steps.NatMap Ty) (b b' : HBlock) : Bool :=
  match b.term, b'.term, b.body.reverse, b'.body.reverse with
  | .base (.br (.var c) nz z), .base (.br (.var c₂) nz' z'),
    ⟨[(c₁, .int 1)], .base (.cmp .ne (.var x) (.imm 256 0))⟩ :: pre,
    ⟨[(c₃, .int 1)], .base (.isZero (.var x'))⟩ :: pre' =>
    c₁ == c && c₂ == c₃ && nz' == z && z' == nz && x == x' && decide (pre = pre') &&
      (ids'.find? c).isNone && (ids.find? c₃).isNone && (tys.find? x).any word256
  | _, _, _, _ => false

theorem neZeroM_eq (f f' : HFunc) (b b' : HBlock) :
    neZeroM f.idSet f'.idSet f'.tyMap b b' = neZero f.ids f'.ids f'.decls b b' := by
  simp only [neZeroM, neZero, HFunc.not_in_idSet, HFunc.tyMap_find?]

def eqOneM (ids' : Steps.NatMap Unit) (tys : Steps.NatMap Ty) (b b' : HBlock) : Bool :=
  match b.term, b'.term, b.body.reverse with
  | .base (.br (.var c) nz z), .base (.br (.var x') nz' z'),
    ⟨[(c₁, .int 1)], .base (.cmp .eq (.var x) (.imm 1 1))⟩ :: pre =>
    c₁ == c && x == x' && nz' == nz && z' == z && decide (b'.body = pre.reverse) && (ids'.find? c).isNone &&
      decide (tys.find? x = some (.int 1))
  | _, _, _ => false

theorem eqOneM_eq (f' : HFunc) (b b' : HBlock) :
    eqOneM f'.idSet f'.tyMap b b' = eqOne f'.ids f'.decls b b' := by
  simp only [eqOneM, eqOne, HFunc.not_in_idSet, HFunc.tyMap_find?]

def blockOkM (ids ids' : Steps.NatMap Unit) (tys : Steps.NatMap Ty) (b b' : HBlock) : Bool :=
  decide (b' = b) ||
    (b'.id == b.id && decide (b'.phis = b.phis) && (neEqM ids ids' b b' || neZeroM ids ids' tys b b' || eqOneM ids' tys b b'))

def blocksOkM (ids ids' : Steps.NatMap Unit) (tys : Steps.NatMap Ty) : List HBlock → List HBlock → Bool
  | [], [] => true
  | b :: bs, b' :: bs' => blockOkM ids ids' tys b b' && blocksOkM ids ids' tys bs bs'
  | _, _ => false

theorem blocksOkM_eq (f f' : HFunc) : ∀ bs bs', blocksOkM f.idSet f'.idSet f'.tyMap bs bs' = blocksOk f.ids f'.ids f'.decls bs bs'
  | [], [] => rfl
  | b :: bs, b' :: bs' => by
    simp only [blocksOkM, blocksOk, blockOkM, blockOk, neEqM_eq, neZeroM_eq, eqOneM_eq, blocksOkM_eq]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

/-- No value is declared at two types. -/
def declUniqueB (f : HFunc) : Bool :=
  let T := f.tyMap
  f.decls.all fun p => T.find? p.1 == some p.2

/-- Syntactic pre-check of a block pair before building `f.idSet`, `f'.idSet`, and `f'.tyMap`. -/
def blockShapeOk (b b' : HBlock) : Bool :=
  decide (b' = b) ||
    (b'.id == b.id && decide (b'.phis = b.phis) &&
      match b.term, b'.term with
      | .base (.br (.var c) nz z), .base (.br (.var c₂) nz' z') =>
        match b.body.reverse with
        | ⟨[(c₁, .int 1)], .base (.cmp .ne x y)⟩ :: pre =>
          c₁ == c && nz' == z && z' == nz &&
            match b'.body.reverse with
            | ⟨[(c₃, .int 1)], .base (.cmp .eq x' y')⟩ :: pre' =>
              c₂ == c₃ && decide (x = x') && decide (y = y') && decide (pre = pre')
            | ⟨[(c₃, .int 1)], .base (.isZero (.var x'))⟩ :: pre' =>
              c₂ == c₃ && decide (x = .var x') && decide (y = .imm 256 0) && decide (pre = pre')
            | _ => false
        | ⟨[(c₁, .int 1)], .base (.cmp .eq (.var x) (.imm 1 1))⟩ :: pre =>
          c₁ == c && x == c₂ && nz' == nz && z' == z && decide (b'.body = pre.reverse)
        | _ => false
      | _, _ => false)

def checkFunc (f f' : HFunc) : Bool :=
  f'.name == f.name && f'.blocks.length == f.blocks.length &&
    decide (f'.params = f.params) && decide (f'.rets = f.rets) &&
    (f.blocks.zip f'.blocks).all (fun p => blockShapeOk p.1 p.2) &&
    (let tys' := f'.tyMap
     blocksOkM f.idSet f'.idSet tys' f.blocks f'.blocks && f'.decls.all fun p => tys'.find? p.1 == some p.2)

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s has its branches canonicalized. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.BrCanon
