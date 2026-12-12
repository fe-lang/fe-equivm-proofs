import Fe.Sonatina.Cfg.AdceHCheck
import Fe.Sonatina.Stage3.Steps.ImmFoldCheck

/-!
# Lightweight `CastAlias` checker definitions

Pure executable definitions for `CastAlias.outerOf`, `OpOk`, `innerOf`, `innersOf`, `lost`,
`aliases`, `entryOk`, `castWf`, `checkFunc`, and `whyFunc`, with no dependency on `H.Sem`,
`EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.CastAlias

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)

/-! ## The statements -/

/-- `u = bitcast t i1`: `(u, t)`. -/
def outerOf (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [(u, .int 1)], .base (.cast .bitcast (.var t) (.int 1)) => some (u, t)
  | _, _ => none

/-- What an operand of the inner cast is: a value declared `i1`, or an `i1` immediate below 2. -/
def OpOk (D : List (Nat × Ty)) (o : Operand) : Prop :=
  (∃ x, o = .var x ∧ (x, Ty.int 1) ∈ D) ∨ ∃ c, o = .imm 1 c ∧ c < 2

instance (D : List (Nat × Ty)) (o : Operand) : Decidable (OpOk D o) := by
  unfold OpOk
  cases o with
  | var x =>
    refine decidable_of_iff (D.any fun p => p.1 == x && match p.2 with | .int 1 => true | _ => false) ?_
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Operand.var.injEq,
      exists_eq_left', reduceCtorEq, false_and, exists_false, or_false]
    constructor
    · rintro ⟨⟨a, b⟩, hm, rfl, hb⟩
      cases b with
      | int w => cases w with | zero => cases hb | succ w' => cases w' with | zero => exact hm | succ _ => cases hb
      | _ => cases hb
    · intro hm; exact ⟨(x, Ty.int 1), hm, rfl, rfl⟩
  | imm w c =>
    refine decidable_of_iff (w = 1 ∧ c < 2) ?_
    constructor
    · rintro ⟨rfl, hc⟩; exact .inr ⟨c, rfl, hc⟩
    · rintro (⟨_, h, _⟩ | ⟨_, h, hc⟩)
      · cases h
      · cases h; exact ⟨rfl, hc⟩

/-- `t = bitcast o i256`, `o` a value declared `i1` or an `i1` immediate below 2: `(t, o)`. -/
def innerOf (D : List (Nat × Ty)) (s : HStmt) : Option (Nat × Operand) :=
  match s.dsts, s.inst with
  | [(t, .int 256)], .base (.cast .bitcast o (.int 256)) => if decide (OpOk D o) then some (t, o) else none
  | _, _ => none

/-! ## The aliases of a pair -/

/-- The inner casts of `g`: `(t, o)` for `t = bitcast o i256` as `innerOf` reads it. -/
def innersOf (g : HFunc) : List (Nat × Operand) :=
  let D := Cfg.declsOf g
  g.blocks.flatMap fun b => b.body.filterMap (innerOf D)

/-- The outer casts of `g` that `f₂` no longer defines: `(u, t)`. -/
def lost (g f₂ : HFunc) : List (Nat × Nat) :=
  let ids₂ := f₂.idSet
  g.blocks.flatMap fun b => b.body.filterMap fun s => match outerOf s with
    | some (u, t) => if inSet ids₂ u then none else some (u, t)
    | none => none

/-- The aliases of the casts `f₂` lost: `u ↦ o` when `t = bitcast o i256` is an inner cast of `g`. -/
def aliases (g f₂ : HFunc) : List (Nat × Operand) :=
  let I := Steps.NatMap.ofList (innersOf g)
  (lost g f₂).filterMap fun (u, t) => (I.find? t).map fun o => (u, o)

/-- `u ↦ o` is an entry the proof can use: `u = bitcast t i1` is a statement of `g`, `t = bitcast o i256` is an inner cast, `o` is
    not itself aliased, and `o` is in scope at `u`'s statement. -/
def entryOk (g : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (I : Steps.NatMap Operand)
    (L : List (Nat × Operand)) (u : Nat) (o : Operand) : Bool :=
  g.blocks.any fun b => b.body.zipIdx.any fun p => match outerOf p.1 with
    | some (u', t) => u' == u && I.find? t == some o && aliasOp L o == o && useOk D T b.id p.2 o
    | none => false

def castWf (g : HFunc) (L : List (Nat × Operand)) : Bool :=
  let S := DomScope.of g
  let I := Steps.NatMap.ofList (innersOf g)
  L.all fun p => entryOk g S.defs S.dom I L p.1 p.2

/-- The check of a pair: `g` is well formed, its variables declared once, the entries are the casts of `g` `f₂` lost, and `f₂` is
    `g` with them substituted and the dead statements removed.  (No entry: refused, so that `AdceH` alone decides such pairs.) -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (g f₂ : HFunc) : Bool :=
  let L := aliases g f₂
  !L.isEmpty && hPre g && decide (DeclsNodup g) && castWf g L && AdceH.checkFunc structs globals (mapFunc L g) f₂

def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (g f₂ : HFunc) : Option String :=
  let L := aliases g f₂
  if L.isEmpty then some "no bitcast chain lost"
  else if !hPre g then some "the input fails hPre"
  else if !decide (DeclsNodup g) then some "a variable is declared twice"
  else if !castWf g L then some "a value the output lost is not `bitcast (bitcast x i256) i1` of a value declared i1 in scope"
  else AdceH.whyFunc structs globals (mapFunc L g) f₂

end Fe.Sonatina.Stage3.Place.CastAlias
