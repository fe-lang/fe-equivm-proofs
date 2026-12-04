import Fe.Sonatina.H.Parse

/-!
# The functions of a module text, as a Lean term (`s3/constref`)

`lake lean scripts/ConstRefKernelGen.lean -- --run scripts/ConstRefKernelGen.lean FILE…`: for each module text (the declarations of a
section, `start_decls` of a sidecar's record, followed by the texts of some functions), the functions as `repr` prints them, which is
what `Stage3/Steps/ConstRefKernel.lean` is made of.
-/

open Fe.Sonatina Fe.Sonatina.H

def main (files : List String) : IO Unit := do
  for f in files do
    IO.println s!"-- {f}"
    match H.Parse.parseModule (← IO.FS.readFile f) with
    | .ok m => IO.println (repr m.funcs)
    | .error e => IO.println s!"ERROR {e}"
