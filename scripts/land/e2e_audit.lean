import Lean

/-!
The end theorems of a generated end-to-end instance (stage `e2e` of the landing tools, `e2e.py`).

`lean --run e2e_audit.lean NAMESPACE MODULE…` imports the MODULEs from LEAN_PATH and prints one JSON object: for
`NAMESPACE.deploy_refines_fe` and `NAMESPACE.runtime_refines_fe`, the constant's kind (`missing` if there is none), the
axioms it depends on and its statement as text.  It judges nothing; `e2e.py` does.

The axioms are collected here by walking every constant the theorem reaches, types and bodies.  `#print axioms` gives the same
set from tables written into the compiled files; this walk reads only the constants themselves.
-/

open Lean

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | _ => "other"

/-- The axioms among the constants `root` reaches. -/
def axiomsOf (env : Environment) (root : Name) : IO (Array Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut out := #[]
  let mut stack := #[root]
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw (IO.userError s!"unknown constant {n}")
    if c matches .axiomInfo _ then out := out.push n
    stack := stack ++ c.type.getUsedConstants
    match c with
    | .defnInfo d => stack := stack ++ d.value.getUsedConstants
    | .thmInfo d => stack := stack ++ d.value.getUsedConstants
    | .opaqueInfo d => stack := stack ++ d.value.getUsedConstants
    | .inductInfo d => stack := stack ++ d.ctors.toArray
    | _ => pure ()
  return out

def main (args : List String) : IO UInt32 := do
  let ns :: mods := args | throw (IO.userError "usage: e2e_audit.lean NAMESPACE MODULE…")
  initSearchPath (← getBuildDir)
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
  let mut out : List (String × Json) := []
  for thm in ["deploy_refines_fe", "runtime_refines_fe"] do
    let n := ns.toName ++ thm.toName
    let j ← match env.find? n with
      | none => pure (Json.mkObj [("kind", "missing")])
      | some c =>
        let axs := (← axiomsOf env n).map (·.toString) |>.qsort (· < ·)
        pure (Json.mkObj [("kind", kindOf c), ("axioms", toJson axs), ("statement", toString c.type)])
    out := out ++ [(n.toString, j)]
  IO.println (Json.mkObj out).compress
  return 0
