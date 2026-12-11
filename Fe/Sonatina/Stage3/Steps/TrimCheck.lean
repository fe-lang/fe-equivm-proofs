import Fe.Sonatina.Cfg.TrimCheck
import Fe.Sonatina.Stage3.Steps.PipeData

/-!
# Trim step checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/Trim.lean` so `EarlyCheck`
runs without importing `Cfg.Trim` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.Trim

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its cutting after calls to the
    functions of the section before the pass that never return. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkTrimH (neverReturns (S'.update pre).module) f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

/-- Why the output block `b'` is not the input's `b` cut after a call to a function that never returns. -/
def whyBlock (nr : String → Bool) (b b' : HBlock) : Option (String × String) :=
  if decide (b' = b) then none
  else if b'.id != b.id then some ("block ids differ", s!"block{b.id} and block{b'.id}")
  else if !decide (b'.phis = b.phis) then some ("phis differ", s!"block{b.id}")
  else if !decide (b'.term = .base .unreachable) then
    some ("the terminator is not `unreachable`", s!"block{b.id}")
  else if !decide (b.body.take b'.body.length = b'.body) then
    some ("the statements are not a prefix of the input's", s!"block{b.id}")
  else match b'.body.getLast?.bind Cfg.calleeOf with
    | some g => if nr g then none else some ("the call is to a function that may return", s!"block{b.id}: %{g}")
    | none => some ("the block does not end in a call", s!"block{b.id}")

/-- Why `checkTrimH nr f f'` fails, as a category and a detail. -/
def whyFunc (nr : String → Bool) (f f' : HFunc) : Option (String × String) :=
  if f'.name != f.name then some ("function name", f'.name)
  else if !decide (f'.params = f.params) then some ("parameters differ", f'.name)
  else if !decide (f'.rets = f.rets) then some ("return types differ", f'.name)
  else if f'.blocks.length != f.blocks.length then some ("number of blocks differs", f'.name)
  else (f.blocks.zip f'.blocks).findSome? fun (b, b') => whyBlock nr b b'

/-- Why `secCheckUpdate S' pre` fails on a section. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none
      else (whyFunc (neverReturns (S'.update pre).module) f f').map fun (cat, d) =>
        s!"{f.name}: {cat} ({d})"

/-- Why `checkUpdate h' init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map fun d => ("init", d)) <|>
    ((whySec h'.runtime runtime).map fun d => ("runtime", d))

end Fe.Sonatina.Stage3.Place.Trim
