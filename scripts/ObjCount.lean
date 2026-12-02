import Fe.Sonatina.H.Parse

/-!
# The handover IR's functions

`lake lean scripts/ObjCount.lean -- --run scripts/ObjCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`) under each `ROOT`, split the module text of its key `ir` (the module Fe hands over,
before any Sonatina step) into the texts of its functions, and read each with `H.Parse.parseHandoverSnapshot`.
A function the reader rejects is classified: `enum` (an enum instruction or type, wave 2), `const` (a
`const.*` instruction or `constref`, wave 2), or `other`, which is a finding.  Prints one line per
rejected function, `path<TAB>class<TAB>function<TAB>reason`, then per `ROOT`: the sidecars, the
functions read and rejected by class (and each distinct `other` reason), the sidecars all of whose
functions are read, and how many statements of each instruction this dialect has for the first time
(`obj.*`, `evm_udivo`, `evm_sdivo`, `bswap`) the read functions have, next to the number of lines of
that instruction's name in the same texts (the two must agree).
-/

open Lean Fe.Sonatina

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

/-- The texts of the functions of a module text: from a `func … {` line to the `}` that ends it. -/
def funcTexts (ir : String) : List String := Id.run do
  let mut out : List String := []
  let mut cur : Option (List String) := none
  for line in ir.splitOn "\n" do
    let t := line.trimAscii.toString
    match cur with
    | none => if t.startsWith "func " && t.endsWith "{" then cur := some [t]
    | some ls =>
      if t == "}" then
        out := out ++ ["\n".intercalate (ls.reverse ++ [t])]
        cur := none
      else cur := some (t :: ls)
  return out

/-- Why a function is rejected: wave 2 (an enum or a constant reference) or not. -/
def classify (e : String) : String :=
  if (e.splitOn "enum").length > 1 || (e.splitOn "#variant").length > 1 then "enum"
  else if (e.splitOn "const.").length > 1 || (e.splitOn "constref").length > 1 then "const"
  else "other"

/-- The kinds of statement this dialect reads for the first time. -/
def instKind : H.HInst → Option String
  | .objAlloc _ => some "obj.alloc"
  | .objProj .. => some "obj.proj"
  | .objIndex .. => some "obj.index"
  | .objLoad .. => some "obj.load"
  | .objStore .. => some "obj.store"
  | .divOvf .udivo .. => some "evm_udivo"
  | .divOvf .sdivo .. => some "evm_sdivo"
  | .bswap _ => some "bswap"
  | _ => none

def kindNames : List String :=
  ["obj.alloc", "obj.proj", "obj.index", "obj.load", "obj.store", "evm_udivo", "evm_sdivo", "bswap"]

/-- The name of the instruction a statement line has: the first word after the `=`, if any. -/
def stmtName (line : String) : String :=
  let t := line.trimAscii.toString
  let rhs := match t.splitOn " = " with
    | _ :: r :: _ => r
    | _ => t
  (rhs.splitOn " ").headD ""

def bump (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  match l.find? (·.1 == k) with
  | some _ => l.map fun (k', n) => if k' == k then (k', n + 1) else (k', n)
  | none => l ++ [(k, 1)]

def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut read := 0
    let mut rej : List (String × Nat) := [("enum", 0), ("const", 0), ("other", 0)]
    let mut others : List (String × Nat × String) := []
    let mut allRead := 0
    let mut unreadable := 0
    let mut counts : List (String × Nat) := kindNames.map (·, 0)
    let mut lines : List (String × Nat) := kindNames.map (·, 0)
    for p in paths do
      let some json := (Json.parse (← IO.FS.readFile p)).toOption
        | IO.println s!"{p}\tJSON error"; unreadable := unreadable + 1; continue
      let some ir := (json.getObjValAs? String "ir").toOption
        | IO.println s!"{p}\tno ir"; unreadable := unreadable + 1; continue
      let mut ok := true
      for text in funcTexts ir do
        match H.Parse.parseHandoverSnapshot text with
        | .ok m =>
          read := read + 1
          for l in text.splitOn "\n" do
            let n := stmtName l
            if kindNames.contains n then lines := bump lines n
          for f in m.funcs do
            for b in f.blocks do
              for s in b.body do
                if let some k := instKind s.inst then counts := bump counts k
        | .error e =>
          ok := false
          let c := classify e
          let name := (((text.splitOn "\n").headD "").take 80).toString
          let key := (e.take 100).toString
          rej := bump rej c
          if c == "other" then
            others := match others.find? (·.1 == key) with
              | some _ => others.map fun (k, n, x) => if k == key then (k, n + 1, x) else (k, n, x)
              | none => others ++ [(key, 1, s!"{p} {name}")]
          IO.println s!"{p}\t{c}\t{name}\t{(e.take 200).toString}"
      if ok then allRead := allRead + 1
    IO.println s!"# {root}: {paths.size} sidecars, {unreadable} unreadable, {allRead} with every function read"
    IO.println s!"#   functions read: {read}"
    for (c, n) in rej do IO.println s!"#   rejected, {c}: {n}"
    for (reason, n, ex) in others do IO.println s!"#     {n} {reason} (e.g. {ex})"
    for (k, n) in counts do
      let m := (lines.find? (·.1 == k)).map (·.2) |>.getD 0
      IO.println s!"#   {k}: {n} statements read, {m} lines of that name in the texts read{if n == m then "" else " DISAGREES"}"
