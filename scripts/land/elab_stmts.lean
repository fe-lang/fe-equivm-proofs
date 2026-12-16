import Lean

/-!
Fingerprints of statements in a built environment (stage `elab` of the landing tools, `runelab.sh`).

`lean --run elab_stmts.lean NAMES MODULE…` imports the MODULEs from LEAN_PATH and prints, for each line of the file
NAMES (a full declaration name, after `!` where the sources do not declare it), tab separated:

- `name  missing` when the environment has no such constant;
- `name  kind  module  type  generated  n  text`: the constant's kind, its module, the fingerprint of its type, and,
  for a name with `!`, the fingerprint of the `n` constants of its own module that the type mentions, directly or through
  one another (a command that generates a theorem generates the definitions it speaks of too, and no source line
  shows them; `-` and `0` without `!`), then the start of the type as text.

A fingerprint hashes the term's structure, 128 bits; binder names, binder kinds and metadata do not count.  Equal terms give
equal fingerprints in any two environments.
-/

open Lean

structure Fp where
  a : UInt64
  b : UInt64
  deriving Inhabited, BEq

namespace Fp
def ofString (s : String) : Fp := ⟨hash s, hash ("2:" ++ s)⟩
def mix (x y : Fp) : Fp := ⟨mixHash x.a y.a, mixHash (mixHash y.b x.b) 0x9e3779b97f4a7c15⟩
def all (tag : String) (xs : List Fp) : Fp := xs.foldl mix (ofString tag)
def toHex (x : Fp) : String :=
  let h (n : UInt64) : String := String.ofList (Nat.toDigits 16 (n.toNat + 2 ^ 64)).tail
  h x.a ++ h x.b
end Fp

/-- The direct subterms, and the fingerprint of the term from theirs. -/
def parts : Expr → List Expr × (List Fp → Fp)
  | .bvar i => ([], fun _ => .ofString s!"bvar {i}")
  | .fvar i => ([], fun _ => .ofString s!"fvar {i.name}")
  | .mvar i => ([], fun _ => .ofString s!"mvar {i.name}")
  | .sort u => ([], fun _ => .ofString s!"sort {u}")
  | .const n us => ([], fun _ => .ofString s!"const {n} {us}")
  | .lit (.natVal n) => ([], fun _ => .ofString s!"nat {n}")
  | .lit (.strVal s) => ([], fun _ => .ofString s!"str {s}")
  | .app f x => ([f, x], .all "app")
  | .lam _ t b _ => ([t, b], .all "lam")
  | .forallE _ t b _ => ([t, b], .all "pi")
  | .letE _ t v b _ => ([t, v, b], .all "let")
  | .mdata _ e => ([e], fun xs => xs.headD default)
  | .proj s i e => ([e], .all s!"proj {s} {i}")

/-- The fingerprint of `e`, each distinct subterm once, without recursion (data fixtures are lists thousands deep). -/
def fpOf (e : Expr) : StateM (Std.HashMap Expr Fp) Fp := do
  let mut stack := [e]
  while !stack.isEmpty do
    let x :: rest := stack | break
    let seen ← get
    if seen.contains x then stack := rest
    else
      let (subs, mk) := parts x
      let todo := subs.filter (!seen.contains ·)
      if todo.isEmpty then
        modify (·.insert x (mk (subs.map (seen.getD · default))))
        stack := rest
      else stack := todo ++ stack
  return (← get).getD e default

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- The constants of module `m` that `e` reaches: through their types, the bodies of definitions, the constructors of
    inductive types.  A theorem's proof is not followed. -/
def reached (env : Environment) (m : ModuleIdx) (e : Expr) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  let mut stack := e.getUsedConstants.toList
  while !stack.isEmpty do
    let n :: rest := stack | break
    stack := rest
    if seen.contains n || env.getModuleIdxFor? n != some m then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    out := out.push n
    let more := match c with
      | .defnInfo d => d.value.getUsedConstants.toList
      | .opaqueInfo d => d.value.getUsedConstants.toList
      | .inductInfo d => d.ctors
      | _ => []
    stack := c.type.getUsedConstants.toList ++ more ++ stack
  return out

def main (args : List String) : IO UInt32 := do
  let names :: mods := args | throw (IO.userError "usage: elab_stmts.lean NAMES MODULE…")
  initSearchPath (← getBuildDir)
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
  let mut cache : Std.HashMap Expr Fp := {}
  for line in (← IO.FS.readFile names).splitOn "\n" do
    if line.isEmpty then continue
    let gen := line.startsWith "!"
    let name := if gen then (line.drop 1).toString else line
    let some c := env.find? name.toName | IO.println s!"{name}\tmissing"; continue
    let (t, cache') := (fpOf c.type).run cache
    cache := cache'
    let some m := env.getModuleIdxFor? name.toName | throw (IO.userError s!"no module for {name}")
    let mut (g, n) := ("-", 0)
    if gen then
      let mut fps := #[]
      for d in reached env m c.type do
        let some i := env.find? d | continue
        let (ty, s) := (fpOf i.type).run cache
        let (val, s) := match i with
          | .defnInfo x => (fpOf x.value).run s
          | .opaqueInfo x => (fpOf x.value).run s
          | _ => ((default : Fp), s)
        cache := s
        fps := fps.push (d.toString, Fp.all s!"{kindOf i} {d}" [ty, val])
      n := fps.size
      g := (Fp.all "generated" ((fps.qsort (·.1 < ·.1)).toList.map (·.2))).toHex
    let text := ((toString c.type).take 1500).toString.map fun ch => if ch == '\n' || ch == '\t' then ' ' else ch
    IO.println s!"{name}\t{kindOf c}\t{env.header.moduleNames[m.toNat]!}\t{t.toHex}\t{g}\t{n}\t{text}"
  return 0
