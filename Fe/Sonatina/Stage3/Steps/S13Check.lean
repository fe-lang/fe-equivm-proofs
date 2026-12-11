import Fe.Sonatina.Cfg.EdgeSplitCheck
import Fe.Sonatina.Stage3.Steps.PipeData

/-!
# S13 edge-split checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/S13.lean` so generated
`S13Check` leaf modules and `MemLeg` run without importing `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.S13

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-- The functions by the byte size of their names, each bucket in the functions' order.  The
    kernel compares two names by their bytes, which costs the more the longer the names' common
    prefix is (`lookupName`'s list scan compared every name before the one sought); names of
    another size need no comparison. -/
def nameMap (l : List HFunc) : Steps.NatMap (List HFunc) :=
  l.foldr (fun f m => m.insert f.name.utf8ByteSize
    (f :: (m.find? f.name.utf8ByteSize).getD [])) .empty

/-- The first function of the name `g`, as `HModule.func?` finds it. -/
def lookupName (m : Steps.NatMap (List HFunc)) (g : String) : Option HFunc :=
  ((m.find? g.utf8ByteSize).getD []).find? (·.name == g)

theorem nameMap_bucket (l : List HFunc) (k : Nat) :
    ((nameMap l).find? k).getD [] = l.filter (·.name.utf8ByteSize == k) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    simp only [nameMap, List.foldr_cons] at ih ⊢
    rw [Steps.NatMap.find?_insert, List.filter_cons]
    by_cases h : k = f.name.utf8ByteSize
    · subst h
      simp [ih]
    · simp [h, Ne.symm h, ih]

/-- `lookupName` on `nameMap l` is the list's `find?`: what `HModule.func?` does. -/
theorem lookupName_nameMap (l : List HFunc) (g : String) :
    lookupName (nameMap l) g = l.find? (·.name == g) := by
  rw [lookupName, nameMap_bucket, List.find?_filter]
  congr 1
  funext a
  by_cases h : a.name = g <;> simp [h]

/-- Section `S'` is section `S`'s with each function the same or an edge split the check accepts,
    and the same entry, symbols, struct types, fixed memory limit and constant globals (which H
    does not read, but which `Sidecar.embedsGlobals` ties to the code of the section it is applied
    to, and which then hold for `S` too). -/
def secCheck (S S' : HSection) : Bool :=
  S'.entry == S.entry && S'.symbols == S.symbols && S'.module.structs == S.module.structs &&
    S'.module.fixedLimit == S.module.fixedLimit && S'.module.globals == S.module.globals &&
    let M := nameMap S.module.funcs
    S'.module.funcs.all fun f' => match lookupName M f'.name with
      | none => false
      | some f => decide (f' = f) || Cfg.checkEdgeSplitH f f'

/-- Both sections of `h'` are those of `h`, with some functions edge-split. -/
def check (h h' : H.Object) : Bool :=
  secCheck h.init h'.init && secCheck h.runtime h'.runtime

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is an edge split of it. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || Cfg.checkEdgeSplitH f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by
    `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.S13
