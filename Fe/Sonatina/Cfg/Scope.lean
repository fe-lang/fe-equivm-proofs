import Fe.Sonatina.Cfg.DefinedH
import Fe.Sonatina.Cfg.EnvFacts
import Fe.Sonatina.Cfg.Rename

/-!
# Shared per-function scope and lookup maps

Computes a function's skeleton, definition map, dominator tree, type map, and id set once
(`DomScope.of`, `HFunc.tyMap`, `HFunc.idSet`), so checkers bind them once per function and
pass them down instead of rebuilding them inside per-element lambdas.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-- Set membership via a `NatMap Unit` built from a list. -/
def natSet (l : List Nat) : NatMap Unit := NatMap.ofList (l.map (·, ()))

/-- Whether `x` is in the `NatMap` set `S`. -/
def inSet (S : NatMap Unit) (x : Nat) : Bool := (S.find? x).isSome

theorem natSet_find?_isSome (l : List Nat) (x : Nat) :
    inSet (natSet l) x = l.contains x := by
  simp only [inSet, natSet, NatMap.find?_ofList]
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.lookup, List.contains_cons]
    by_cases h : x = a
    · simp [h]
    · have h1 : (x == a) = false := by simpa using h
      simp [h1, ih]

theorem natSet_find?_isNone (l : List Nat) (x : Nat) :
    ((natSet l).find? x).isNone = !l.contains x := by
  rw [← natSet_find?_isSome l x, inSet]
  cases (natSet l).find? x <;> rfl

/-- The value ids of `f` as a `NatMap` set. -/
def _root_.Fe.Sonatina.H.HFunc.idSet (f : HFunc) : NatMap Unit := natSet f.ids

theorem HFunc.in_idSet (f : HFunc) (x : Nat) : inSet f.idSet x = f.ids.contains x :=
  natSet_find?_isSome f.ids x

theorem HFunc.not_in_idSet (f : HFunc) (x : Nat) : (f.idSet.find? x).isNone = !f.ids.contains x :=
  natSet_find?_isNone f.ids x

/-- The declared types of `f` as a `NatMap Ty`. -/
def _root_.Fe.Sonatina.H.HFunc.tyMap (f : HFunc) : NatMap Ty := NatMap.ofList f.decls

theorem HFunc.tyMap_find? (f : HFunc) (x : Nat) : f.tyMap.find? x = f.decls.lookup x :=
  NatMap.find?_ofList f.decls x

theorem HFunc.tyMap_find?_declsOf (f : HFunc) (x : Nat) : f.tyMap.find? x = (declsOf f).lookup x :=
  NatMap.find?_ofList f.decls x

/-- `hPre` from a precomputed skeleton and dominator tree. -/
def hPreWith (F : Func) (T : DomTree) : Bool :=
  F.cfgOk && T.valid F && ssa F T

/-- Dominance scope of a function: skeleton, definitions, and dominator tree, computed once. -/
structure DomScope where
  skel : Func
  defs : NatMap Steps.Def
  dom : DomTree

def DomScope.of (f : HFunc) : DomScope :=
  let F := f.skel
  ⟨F, defsOf F, domTree F⟩

theorem DomScope.skel_of (f : HFunc) : (DomScope.of f).skel = f.skel := rfl
theorem DomScope.defs_of (f : HFunc) : (DomScope.of f).defs = defsOf f.skel := rfl
theorem DomScope.dom_of (f : HFunc) : (DomScope.of f).dom = f.dom := rfl
theorem DomScope.hPreWith_of (f : HFunc) : hPreWith (DomScope.of f).skel (DomScope.of f).dom = hPre f := rfl

end Fe.Sonatina.Cfg
