import Fe.Sonatina.H.StepSyntax
import Fe.Sonatina.Syntax

/-!
# Lookups and updates of H sections by name, for the kernel (`s3/kernel1`)

`HModule.func?` and `HModule.update` compare names with `String` `==`, which the kernel evaluates by the bytes of
both strings: a scan of a module's functions by name costs as much as the work it finds.  `nameEq` compares the byte
sizes first, which are numbers; these are the same functions with it, equal to the originals (`funcN_eq`,
`updateF_eq`), for the checkers and examples the kernel decides.
-/

namespace Fe.Sonatina.H

open Fe.Sonatina

theorem find_nameEq (fs : List HFunc) (n : String) :
    fs.find? (nameEq ·.name n) = fs.find? (·.name == n) := by
  have : (fun x : HFunc => nameEq x.name n) = (fun x : HFunc => x.name == n) :=
    funext fun x => nameEq_eq _ _
  rw [this]

/-- `HModule.func?`, with the names compared by `nameEq`. -/
def HModule.funcN (M : HModule) (name : String) : Option HFunc := M.funcs.find? (nameEq ·.name name)

theorem HModule.funcN_eq (M : HModule) (name : String) : M.funcN name = M.func? name := by
  unfold HModule.funcN HModule.func?
  rw [find_nameEq]

/-- `HModule.update`, with the names compared by `nameEq`. -/
def HModule.updateF (M : HModule) (fs : List HFunc) : HModule :=
  { M with funcs := M.funcs.map fun g => (fs.find? (nameEq ·.name g.name)).getD g }

theorem HModule.updateF_eq (M : HModule) (fs : List HFunc) : M.updateF fs = M.update fs := by
  unfold HModule.updateF HModule.update
  congr 1
  apply List.map_congr_left
  intro g _
  rw [find_nameEq]

/-- `HSection.update`, with the names compared by `nameEq`. -/
def HSection.updateF (S : HSection) (fs : List HFunc) : HSection :=
  { S with module := S.module.updateF fs }

theorem HSection.updateF_eq (S : HSection) (fs : List HFunc) : S.updateF fs = S.update fs := by
  unfold HSection.updateF HSection.update
  rw [HModule.updateF_eq]

end Fe.Sonatina.H
