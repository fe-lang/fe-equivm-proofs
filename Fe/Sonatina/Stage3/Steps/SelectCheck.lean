import Fe.Sonatina.Stage3.Steps.PipeData

/-!
# Section selection checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/Select.lean` so generated
`SelectCheck` leaf modules run without importing `Slice3f` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.Select

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.Early.Head

/-- The names a function calls: the callee of each `call` statement. -/
def callees (f : HFunc) : List String :=
  f.blocks.flatMap fun b => b.body.filterMap fun s =>
    match s.inst with
    | .base (.call c _) => some c
    | _ => none

/-- A section is a selection of the module `M` for the entry `ent`: its entry, its declarations and each of its functions
    (by name, `HModule.funcN`: `func?` with the names compared by size first, for the kernel). -/
def secCheck (M : HModule) (ent : String) (S : HSection) : Bool :=
  decide (S.entry = ent) && decide (Decls.ofModule S.module = Decls.ofModule M) &&
    S.module.funcs.all (fun f => decide (M.funcN f.name = some f))

/-- Both sections of `h` are selections of `M`, from the entries `ei` and `er`. -/
def check (M : HModule) (ei er : String) (h : H.Object) : Bool :=
  secCheck M ei h.init && secCheck M er h.runtime

/-- Pure module-level function inclusion check: every function of `M₂` appears identically by name
    in `M₁` (used for `dead_func_elim`, `inline` drops, and `U → M_0` selection in `slice3g`). -/
def funcsSubB (M₁ M₂ : HModule) : Bool :=
  M₂.funcs.all fun f => decide (M₁.funcN f.name = some f)

/-- What the compiler does of a selection, which soundness does not need: the entry is a function of the section, and
    every function the section calls is one of its functions. -/
def secLint (ent : String) (S : HSection) : Bool :=
  (S.module.func? ent).isSome && S.module.funcs.all fun f => (callees f).all fun c => (S.module.func? c).isSome

/-- Both sections of `h` pass `secLint`, from the entries `ei` and `er`. -/
def lint (ei er : String) (h : H.Object) : Bool := secLint ei h.init && secLint er h.runtime

/-- The first reason `secCheck` refuses a section, if it does. -/
def secWhy (M : HModule) (ent : String) (S : HSection) : Option String :=
  if S.entry ≠ ent then some s!"the section's entry {S.entry} is not the object declaration's {ent}"
  else if Decls.ofModule S.module ≠ Decls.ofModule M then some "the declarations are not the module's"
  else if let some f := S.module.funcs.find? (fun f => !decide (M.func? f.name = some f)) then
    some s!"{f.name}: not the function the module has of that name"
  else none

/-- The first section `check` refuses, with its reason: `(section, reason)`. -/
def why (M : HModule) (ei er : String) (h : H.Object) : Option (String × String) :=
  (secWhy M ei h.init).map ("init", ·) <|> (secWhy M er h.runtime).map ("runtime", ·)

/-- The first reason `secLint` refuses a section, if it does. -/
def secLintWhy (ent : String) (S : HSection) : Option String :=
  if (S.module.func? ent).isNone then some s!"the entry {ent} is not a function of the section"
  else if let some f := S.module.funcs.find? (fun f => !(callees f).all fun c => (S.module.func? c).isSome) then
    some s!"{f.name}: calls a function the section lacks"
  else none

/-- The first section `lint` refuses, with its reason: `(section, reason)`. -/
def lintWhy (ei er : String) (h : H.Object) : Option (String × String) :=
  (secLintWhy ei h.init).map ("init", ·) <|> (secLintWhy er h.runtime).map ("runtime", ·)

end Fe.Sonatina.Stage3.Place.Select
