import Fe.Sonatina.H.Parse

/-!
# The functions of the handover IR and of the early passes, read by H

`lake lean scripts/ObjCount.lean -- --run scripts/ObjCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`) under each `ROOT`, read each function text with `H.Parse.parseSectionModule`,
after the declarations of its module (its target line, types and globals): so a type that is an enum
is known as one.  A text is

- *readable* if the reader accepts it and it names no wave-2 construct (`enum`, `#variant`, `const.`,
  `constref`: a text with one that the reader accepts has no meaning in H yet, so it is not counted);
- *wave 2* if it is rejected for an enum (`enum`) or a constant (`const`), or the reader accepts it
  but it names one (`wave2 read`);
- *other* if it is rejected for anything else, which is a finding.

Two parts per `ROOT`:

1. `ir`: each function of the module text of the key `ir` (the module Fe hands over, before any
   Sonatina step), with the module's declarations.
2. `pre`: the texts of `sections[*].lowering.pre_machine_steps` (the early passes), by pass: each
   `out` text of each step of the pass, with the declarations of the latest pass that gives them
   (`start_decls` before the first); `lowered` as the pass `(lowered)`; and, as `(before obj_lower)`,
   each function as the last pass before `obj_lower` that lists it leaves it, else `lowered`.

Prints one line per `other` rejection, `path<TAB>part<TAB>pass<TAB>function<TAB>reason`, then the
counts per part and pass, and for `ir` and for `(before obj_lower)` the statements of the
instructions this dialect has for the first time (`obj.*`, `evm_udivo`, `evm_sdivo`, `bswap`) the
readable functions have, next to the number of lines of that instruction's name in the same texts
(the two must agree).
-/

open Lean Fe.Sonatina

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

/-- A module text split into its declarations (the lines outside functions and objects) and the
    texts of its functions (from a `func … {` line to the `}` that ends it). -/
def splitModule (ir : String) : String × List String := Id.run do
  let mut decls : Array String := #[]
  let mut funcs : Array String := #[]
  let mut cur : Option (List String) := none
  let mut inObject := false
  for line in ir.splitOn "\n" do
    let t := line.trimAscii.toString
    match cur with
    | some ls =>
      if t == "}" then
        funcs := funcs.push ("\n".intercalate (ls.reverse ++ [t]))
        cur := none
      else cur := some (t :: ls)
    | none =>
      if inObject then inObject := line != "}"
      else if t.startsWith "func " && t.endsWith "{" then cur := some [t]
      else if line.startsWith "object " then inObject := true
      else decls := decls.push line
  return ("\n".intercalate decls.toList, funcs.toList)

/-- The words that mark a wave-2 construct. -/
def wave2Words : List String := ["enum", "#variant", "const.", "constref"]

def mentions (text w : String) : Bool := (text.splitOn w).length > 1

/-- Why a function is rejected: wave 2 (an enum or a constant) or not. -/
def classify (text e : String) : String :=
  if mentions e "enum" || mentions e "#variant" then "enum"
  else if mentions e "const." || mentions e "constref" then "const"
  else if mentions text "enum" || mentions text "#variant" then "enum"
  else if mentions text "const." || mentions text "constref" then "const"
  else "other"

/-- The kinds of statement this dialect reads for the first time. -/
def instKind : H.HInst → Option String
  | .objAlloc _ => some "obj.alloc"
  | .objProj .. => some "obj.proj"
  | .objIndex .. => some "obj.index"
  | .objLoad .. => some "obj.load"
  | .objStore .. => some "obj.store"
  | .objMaterializeStack .. => some "obj.materialize.stack"
  | .divOvf .udivo .. => some "evm_udivo"
  | .divOvf .sdivo .. => some "evm_sdivo"
  | .bswap _ => some "bswap"
  | _ => none

def kindNames : List String :=
  ["obj.alloc", "obj.proj", "obj.index", "obj.load", "obj.store", "obj.materialize.stack",
    "evm_udivo", "evm_sdivo", "bswap"]

/-- The name of the instruction a statement line has: the first word after the `=`, if any. -/
def stmtName (line : String) : String :=
  let t := line.trimAscii.toString
  let rhs := match t.splitOn " = " with
    | _ :: r :: _ => r
    | _ => t
  (rhs.splitOn " ").headD ""

def bump (l : List (String × Nat)) (k : String) (n : Nat := 1) : List (String × Nat) :=
  match l.find? (·.1 == k) with
  | some _ => l.map fun (k', m) => if k' == k then (k', m + n) else (k', m)
  | none => l ++ [(k, n)]

/-- How many texts of a part were readable, wave 2, or other. -/
structure Tally where
  texts : Nat := 0
  readable : Nat := 0
  wave2Read : Nat := 0
  enum : Nat := 0
  const : Nat := 0
  other : Nat := 0
  deriving Inhabited

/-- The tally after a text the reader accepts (`wave2`: it names a wave-2 construct). -/
def Tally.read (t : Tally) (wave2 : Bool) : Tally :=
  { t with texts := t.texts + 1, readable := t.readable + (if wave2 then 0 else 1), wave2Read := t.wave2Read + (if wave2 then 1 else 0) }

/-- The tally after a text the reader rejects, for the reason `c`. -/
def Tally.reject (t : Tally) (c : String) : Tally :=
  { t with texts := t.texts + 1, enum := t.enum + (if c == "enum" then 1 else 0), const := t.const + (if c == "const" then 1 else 0), other := t.other + (if c == "other" then 1 else 0) }

def Tally.show (t : Tally) : String :=
  s!"texts {t.texts}, readable {t.readable}, wave 2: rejected for an enum {t.enum}, for a constant {t.const}, read but naming one {t.wave2Read}, other {t.other}"

/-- The state of a run over one root. -/
structure Cnt where
  tallies : List (String × Tally) := []
  others : List (String × Nat × String) := []
  counts : List (String × Nat) := []
  lines : List (String × Nat) := []

def Cnt.tally (a : Cnt) (key : String) (f : Tally → Tally) : Cnt :=
  match a.tallies.find? (·.1 == key) with
  | some _ => { a with tallies := a.tallies.map fun (k, t) => if k == key then (k, f t) else (k, t) }
  | none => { a with tallies := a.tallies ++ [(key, f {})] }

/-- Read one function text after the declarations `decls`, count it under `key`, and print it if it
    is rejected for another reason than wave 2.  With `kinds`, count the statements of the new
    instructions of a readable text. -/
def readOne (a : Cnt) (path : System.FilePath) (key : String) (decls text : String) (kinds : Bool) :
    IO Cnt := do
  let name := (((text.splitOn "\n").headD "").take 80).toString
  match H.Parse.parseSectionModule (decls ++ "\n" ++ text) with
  | .ok m =>
    let wave2 := wave2Words.any (mentions text)
    let mut a := a.tally key fun t => t.read wave2
    if kinds && !wave2 then
      for l in text.splitOn "\n" do
        let n := stmtName l
        if kindNames.contains n then a := { a with lines := bump a.lines s!"{key}|{n}" }
      for f in m.funcs do
        for b in f.blocks do
          for s in b.body do
            if let some k := instKind s.inst then a := { a with counts := bump a.counts s!"{key}|{k}" }
    return a
  | .error e =>
    let c := classify text e
    let mut a := a.tally key fun t => t.reject c
    if c == "other" then
      IO.println s!"{path}\t{key}\t{name}\t{(e.take 200).toString}"
      let reason := (e.take 100).toString
      a := { a with others := match a.others.find? (·.1 == reason) with
        | some _ => a.others.map fun (k, n, x) => if k == reason then (k, n + 1, x) else (k, n, x)
        | none => a.others ++ [(reason, 1, s!"{path} {key} {name}")] }
    return a

def arrOf (j : Json) (k : String) : Array Json := (j.getObjValAs? (Array Json) k).toOption.getD #[]

def strOf (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption

/-- The `out` text of each function a pass lists, in order. -/
def passOuts (p : Json) : List (String × String) :=
  (arrOf p "steps").toList.flatMap fun st => (arrOf st "funcs").toList.filterMap fun f => do
    let o ← (f.getObjVal? "out").toOption
    return (← strOf o "func", ← strOf o "text")

def main (roots : List String) : IO Unit := do
  for root in roots do
    let paths ← sidecarsUnder root
    let mut a : Cnt := {}
    let mut unreadable := 0
    for p in paths do
      let some json := (Json.parse (← IO.FS.readFile p)).toOption
        | IO.println s!"{p}\tJSON error"; unreadable := unreadable + 1; continue
      let some ir := strOf json "ir"
        | IO.println s!"{p}\tno ir"; unreadable := unreadable + 1; continue
      -- Part 1: the handover IR.
      let (decls, funcs) := splitModule ir
      for text in funcs do a ← readOne a p "ir" decls text true
      -- Part 2: the early passes.
      for sec in arrOf json "sections" do
        let some low := (sec.getObjVal? "lowering").toOption | continue
        let some pm := (low.getObjVal? "pre_machine_steps").toOption | continue
        let mut decls := (strOf pm "start_decls").getD ""
        let mut cur : List (String × String) :=
          (arrOf pm "lowered").toList.filterMap fun f => do return (← strOf f "func", ← strOf f "text")
        for (_, text) in cur do a ← readOne a p "pre (lowered)" decls text false
        let mut seenObjLower := false
        for pass in arrOf pm "passes" do
          let kind := (strOf pass "kind").getD "?"
          if kind == "obj_lower" && !seenObjLower then
            seenObjLower := true
            for (_, text) in cur do a ← readOne a p "pre (before obj_lower)" decls text true
          if let some d := strOf pass "decls" then decls := d
          for (g, text) in passOuts pass do
            a ← readOne a p s!"pre {kind}" decls text false
            if !seenObjLower then
              cur := if cur.any (·.1 == g) then cur.map fun (k, t) => if k == g then (k, text) else (k, t)
                else cur ++ [(g, text)]
    IO.println s!"# {root}: {paths.size} sidecars, {unreadable} unreadable"
    for (key, t) in a.tallies do IO.println s!"#   {key}: {t.show}"
    for (reason, n, ex) in a.others do IO.println s!"#     {n} {reason} (e.g. {ex})"
    for key in ["ir", "pre (before obj_lower)"] do
      for k in kindNames do
        let n := ((a.counts.find? (·.1 == s!"{key}|{k}")).map (·.2)).getD 0
        let m := ((a.lines.find? (·.1 == s!"{key}|{k}")).map (·.2)).getD 0
        IO.println s!"#   {key}, {k}: {n} statements read, {m} lines of that name in the readable texts{if n == m then "" else " DISAGREES"}"
