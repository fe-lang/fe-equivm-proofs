import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.ObjLowerLayout

/-!
# The layout of the lowered enums on a corpus (`s3/enumtier`, step 1)

`lake lean scripts/EnumLayoutCount.lean -- --run scripts/EnumLayoutCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`) under each `ROOT`, read the records (`S13.objectsOf`) and, in each section, run
`ObjLower.tableOk` on the struct table before `obj_lower` and the one after it.  A section whose `obj_lower` step has
no declarations before it (it changed none) is checked with the table after it as both.  Prints one line per sidecar and
section, `path<TAB>section<TAB>enums<TAB>lowered<TAB>dead enums checked<TAB>dead structs<TAB>live enums with an enum payload<TAB>verdict<TAB>reason`, where
`verdict` is `ok`, `refused` (`tableOk` says why) or `unread` (the step is not read).  A declared enum the pass did
not lower (dead) has its layout computed too and compared with the size of the enum: that is `dead enums checked`.
Then, per `ROOT`, the sidecars, sections, enums, lowered enums, dead enums checked, and the reasons of the refusals.
-/

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13
  Fe.Sonatina.Stage3.Place.ObjLower

/-- A dead enum's layout computed on the table after the pass: the size of the struct it would be, equal to the size of the
    enum.  `none` if the layout does not exist or the sizes differ. -/
def deadOk (structs structs' : List (String × List Ty)) (em : EnumMap) (E : String) : Bool :=
  match enumVariants structs E with
  | none => false
  | some vs =>
    match payloadParts structs' (vs.map (·.map (lowerTyE em))) with
    | none => false
    | some parts =>
      match parts.mapM (fun p => wordsOf structs' p.2) with
      | none => false
      | some ws => H.sizeOf structs sizeFuel (.enum E) == some (32 + 32 * ws.foldl (· + ·) 0)

/-- A type holds an enum by value: the pass does not lower it (a dead enum with such a payload has no layout:
    `join_words` of Sonatina asserts the payload words are integral). -/
def holdsEnum (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .enum _ => true
  | 0, _ => false
  | fuel + 1, .array e _ => holdsEnum structs fuel e
  | fuel + 1, .struct n => (structs.lookup n).getD [] |>.any (holdsEnum structs fuel)
  | _, _ => false

/-- A dead enum with an enum in a payload. -/
def deadNested (structs structs' : List (String × List Ty)) (em : EnumMap) (E : String) : Bool :=
  match enumVariants structs E with
  | none => false
  | some vs => vs.any (·.any fun t => holdsEnum structs' sizeFuel (lowerTyE em t))

structure Row where
  sec : String
  enums : Nat
  lowered : Nat
  deadChecked : Nat
  deadStructs : Nat
  nestedLive : Nat
  verdict : String
  reason : String

def secRow (sec : String) (structs structs' : List (String × List Ty)) : Row :=
  let enums := enumNames structs
  match tableOk structs structs' with
  | .error e => ⟨sec, enums.length, 0, 0, 0, 0, "refused", e⟩
  | .ok (em, dead, _) =>
    let nl := (em.filter fun (E, _) => ((enumVariants structs E).getD []).any (·.any (holdsEnum structs sizeFuel))).length
    let deads := enums.filter fun E => (em.lookup E).isNone && !deadNested structs structs' em E
    let nested := enums.filter fun E => (em.lookup E).isNone && deadNested structs structs' em E
    let good := deads.filter (deadOk structs structs' em)
    if good.length == deads.length then
      ⟨sec, enums.length, em.length, good.length, dead.length, nl, "ok", if nested.isEmpty then "" else s!"{nested.length} dead enums hold an enum"⟩
    else ⟨sec, enums.length, em.length, good.length, dead.length, nl, "refused",
      s!"a dead enum's layout: {deads.filter fun E => !deadOk structs structs' em E}"⟩

def rowsOf (text : String) : List Row :=
  match objectsOf text with
  | .error e => [⟨"", 0, 0, 0, 0, 0, "unread", s!"no records: {(e.take 100).toString}"⟩]
  | .ok (f, d, e, m, r, h, _) =>
    let hAfter := d.before (e.before (m.before (r.before h)))
    match f.objLower with
    | .unread why => [⟨"", 0, 0, 0, 0, 0, "unread", s!"obj_lower: {(why.take 100).toString}"⟩]
    | .step c =>
      let hBefore := c.before hAfter
      [secRow "init" hBefore.init.module.structs hAfter.init.module.structs,
       secRow "runtime" hBefore.runtime.module.structs hAfter.runtime.module.structs]

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def countBy (xs : List String) : List (String × Nat) :=
  xs.foldl (fun acc x => match acc.find? (·.1 == x) with
    | some _ => acc.map fun (k, n) => if k == x then (k, n + 1) else (k, n)
    | none => acc ++ [(x, 1)]) []

def main (roots : List String) : IO Unit := do
  for root in roots do
    let mut rows : List Row := []
    let paths ← sidecarsUnder root
    for p in paths do
      for r in rowsOf (← IO.FS.readFile p) do
        IO.println s!"{p}\t{r.sec}\t{r.enums}\t{r.lowered}\t{r.deadChecked}\t{r.deadStructs}\t{r.nestedLive}\t{r.verdict}\t{r.reason}"
        rows := rows ++ [r]
    let sum (g : Row → Nat) := (rows.map g).foldl (· + ·) 0
    let v (s : String) := (rows.filter (·.verdict == s)).length
    IO.println s!"# {root}: {paths.size} sidecars, {rows.length} sections, ok {v "ok"}, refused {v "refused"}, unread {v "unread"}; \
      enums {sum (·.enums)}, lowered {sum (·.lowered)}, dead enums checked {sum (·.deadChecked)}, dead structs {sum (·.deadStructs)}, live enums with an enum payload {sum (·.nestedLive)}"
    for (e, n) in countBy ((rows.filter (·.reason != "")).map fun r => r.verdict ++ ": " ++ (r.reason.take 100).toString) do
      IO.println s!"#   x{n}: {e}"
