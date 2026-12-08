/-!
# The texts of the module optimizer's record (sidecar version 14, `s4/modsteps`)

The record `module_steps` (`ModRead.lean`) is a replay of texts: from `ir_unoptimized`, each step changes the text of one
function, by line edits or, for an inlined call, by a rebuild from the caller, the callee and the site the compiler
records.  This file is that replay on strings, as the format specifies it (`s4/modsteps/HANDOFF-RUST.md`, "The format";
Sonatina's `object/module_steps.rs` is the reference, `measure/final_measure.py` a second implementation):

- `ModuleText`: a module's text as its declarations, its functions (name and text, in module order) and the rest (the
  objects); `ModuleText.parse` splits it as the writer writes it (no `declare` line: Fe's modules have none).
- `applyEdits`: the edits `[START, REMOVED, INSERTED]` of a function's text, sorted, neither overlapping nor touching.
- `FuncText`: a function's text as its first line and its blocks, each a list of statement lines; `rebuild` is the text of
  a caller after an inlined call (`Site`), by its shape: `remove`, `splice`, `splice_term`, `full`.

Nothing here is trusted: the replay only says which functions each step lists and how they stood before it, and it must end
at the text of `ir` (`ModRead.recordOf` checks it); a wrong replay is a refusal, never a wrong theorem.
-/

namespace Fe.Sonatina.Stage3.Place.ModText

/-! ## Lines and module texts -/

/-- The text without its first `n` characters. -/
def sDrop (s : String) (n : Nat) : String := (s.drop n).toString

/-- The text without its last `n` characters. -/
def sDropEnd (s : String) (n : Nat) : String := (s.dropEnd n).toString

/-- The lines of a text, each with its `\n`; a text that is not empty ends with one. -/
def linesOf (t : String) : Except String (List String) :=
  if t.isEmpty then pure []
  else if !t.endsWith "\n" then throw "a text that does not end with a new line"
  else pure ((t.splitOn "\n").dropLast.map (· ++ "\n"))

/-- The name of a function from its first line: the text between `%` and `(`. -/
def funcName (line : String) : Except String String :=
  match line.splitOn "%" with
  | _ :: r :: rs =>
    match ("%".intercalate (r :: rs)).splitOn "(" with
    | n :: _ :: _ => pure n
    | _ => throw s!"no function name in {sDropEnd line 1}"
  | _ => throw s!"no function name in {sDropEnd line 1}"

/-- A module's text as the writer writes it: its declarations (the lines before the first function), each function's name and
    text (from its `func` line to its `}` line, each followed by an empty line) in module order, and the rest (the objects). -/
structure ModuleText where
  decls : String
  funcs : Array (String × String)
  rest : String
  deriving Repr, Inhabited

/-- The text of a function from its line `j` to its `}` line, and the line after that. -/
partial def funcBody (ls : Array String) (j : Nat) (text : String) : Except String (String × Nat) :=
  match ls[j]? with
  | some l => if l == "}\n" then pure (text ++ l, j + 1) else funcBody ls (j + 1) (text ++ l)
  | none => throw "a function with no `}` line"

/-- The functions from the line `k` on, each up to its `}` line and the empty line after it, and the lines after them. -/
partial def takeFuncs (ls : Array String) (k : Nat) (acc : Array (String × String)) :
    Except String (Array (String × String) × Nat) := do
  match ls[k]? with
  | some head =>
    if !head.startsWith "func " then return (acc, k)
    let name ← funcName head
    let (text, j) ← (funcBody ls k "").mapError (s!"{name}: " ++ ·)
    let j := if ls[j]? == some "\n" then j + 1 else j
    takeFuncs ls j (acc.push (name, text))
  | none => return (acc, k)

/-- The parts of a module's text.  A `declare` line is an error: Fe's modules have none, and the record does not name one. -/
def ModuleText.parse (text : String) : Except String ModuleText := do
  let ls := (← linesOf text).toArray
  let some k := (ls.toList.drop 1).findIdx? (fun l => l.startsWith "func " || l.startsWith "declare ")
    | throw "the module has no function"
  let k := k + 1
  if ls[k]!.startsWith "declare " then throw "the module has a declare line"
  let (funcs, j) ← takeFuncs ls k #[]
  return { decls := String.join (ls.toList.take k), funcs, rest := String.join (ls.toList.drop j) }

/-! ## Line edits -/

/-- The text `before` with the edits `[START, REMOVED, INSERTED]`: each replaces the lines `START .. START+REMOVED` of
    `before` (numbered from 0) by `INSERTED`, whole lines; the edits are sorted, and neither overlap nor touch. -/
def applyEdits (before : String) (edits : List (Nat × Nat × String)) : Except String String := do
  let ls := (← linesOf before).toArray
  let mut out := ""
  let mut pos := 0
  let mut first := true
  for (s, r, ins) in edits do
    unless first || s > pos do throw s!"the edit at line {s} overlaps or touches the one before it"
    unless s + r ≤ ls.size do throw s!"the edit at line {s} removes {r} lines of {ls.size}"
    unless ins.isEmpty || ins.endsWith "\n" do throw s!"the edit at line {s} inserts a text that is not whole lines"
    first := false
    for i in [pos:s] do out := out ++ ls[i]!
    out := out ++ ins
    pos := s + r
  for i in [pos:ls.size] do out := out ++ ls[i]!
  return out

/-! ## References in a statement line -/

def identChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The digits at the start of `cs`, and the rest. -/
def digitsOf (cs : List Char) : List Char × List Char := (cs.takeWhile Char.isDigit, cs.dropWhile Char.isDigit)

/-- `cs` is a reference's digits: some digits, followed by no identifier character. -/
def refDigits (cs : List Char) : Option (Nat × List Char) :=
  let (ds, rest) := digitsOf cs
  if ds.isEmpty || (rest.head?.any identChar) then none else some (ds.asString.toNat!, rest)

/-- Each value reference `v<n>` (at the start of the line, or after a space or `(`) replaced by `f n`, from left to right. -/
partial def subValuesGo (f : Nat → Except String String) (prev : Option Char) (cs : List Char) (acc : String) :
    Except String String :=
  match cs with
  | [] => pure acc
  | c :: rest =>
    if c == 'v' && (prev.isNone || prev == some ' ' || prev == some '(') then
      match refDigits rest with
      | some (n, rest') => do
        let s ← f n
        subValuesGo f (some '0') rest' (acc ++ s)
      | none => subValuesGo f (some c) rest (acc.push c)
    else subValuesGo f (some c) rest (acc.push c)

/-- Each block reference `block<n>` (after a space) replaced by `f n`, from left to right. -/
partial def subBlocksGo (f : Nat → Except String String) (prev : Option Char) (cs : List Char) (acc : String) :
    Except String String :=
  match cs with
  | [] => pure acc
  | c :: rest =>
    if c == 'b' && prev == some ' ' && rest.take 4 == "lock".toList then
      match refDigits (rest.drop 4) with
      | some (n, rest') => do
        let s ← f n
        subBlocksGo f (some '0') rest' (acc ++ s)
      | none => subBlocksGo f (some c) rest (acc.push c)
    else subBlocksGo f (some c) rest (acc.push c)

/-- The line with its value references mapped by `value`, then its block references by `block` (`none`: unmapped, an
    error). -/
def mapRefs (line : String) (value block : Nat → Option String) : Except String String := do
  let v ← subValuesGo (fun n => match value n with | some s => pure s | none => throw s!"unmapped v{n}") none
    line.toList ""
  subBlocksGo (fun n => match block n with | some s => pure s | none => throw s!"unmapped block{n}") none v.toList ""

/-- The value references of a text, in order. -/
partial def valueRefsGo (prev : Option Char) (cs : List Char) (acc : Array Nat) : Array Nat :=
  match cs with
  | [] => acc
  | c :: rest =>
    if c == 'v' && (prev.isNone || prev == some ' ' || prev == some '(') then
      match refDigits rest with
      | some (n, rest') => valueRefsGo (some '0') rest' (acc.push n)
      | none => valueRefsGo (some c) rest acc
    else valueRefsGo (some c) rest acc

/-- The block references of a text, in order. -/
partial def blockRefsGo (prev : Option Char) (cs : List Char) (acc : Array Nat) : Array Nat :=
  match cs with
  | [] => acc
  | c :: rest =>
    if c == 'b' && prev == some ' ' && rest.take 4 == "lock".toList then
      match refDigits (rest.drop 4) with
      | some (n, rest') => blockRefsGo (some '0') rest' (acc.push n)
      | none => blockRefsGo (some c) rest acc
    else blockRefsGo (some c) rest acc

/-- The operands of a list, split at the spaces outside `()[]{}<>`. -/
def splitOperands (text : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut depth : Int := 0
  let mut cur := ""
  for c in text.toList do
    if "([{<".contains c then
      depth := depth + 1
      cur := cur.push c
    else if ")]}>".contains c then
      depth := depth - 1
      cur := cur.push c
    else if c == ' ' && depth == 0 then
      unless cur.isEmpty do out := out.push cur
      cur := ""
    else cur := cur.push c
  unless cur.isEmpty do out := out.push cur
  return out.toList

/-- The operands of a `return` line: `return;` none, `return x;` one, `return (a, b);` each; `none` for another line. -/
def returnOperands (line : String) : Option (List String) :=
  if !(line.startsWith "return" && line.endsWith ";") then none
  else
    let values := sDropEnd (sDrop line 6) 1
    if values.isEmpty then some []
    else
      let values := sDrop values 1
      if values.startsWith "(" && values.endsWith ")" then some ((sDropEnd (sDrop values 1) 1).splitOn ", ")
      else some [values]

/-- A phi line `d = phi (x1 blockB1) ...;`: its definition and its operands, each a text and a block; `none` for another line. -/
def parsePhi (line : String) : Option (String × List (String × Nat)) := do
  let d :: rest := line.splitOn " = phi " | none
  if rest.isEmpty then none
  let args := sDropEnd (" = phi ".intercalate rest) 1
  let ops ← (splitOperands args).mapM fun a => do
    let inner := sDropEnd (sDrop a 1) 1
    let parts := inner.splitOn " "
    let b ← parts.getLast?
    unless b.startsWith "block" do none
    let n ← (sDrop b 5).toNat?
    some (" ".intercalate parts.dropLast, n)
  some (d, ops)

def writePhi (d : String) (ops : List (String × Nat)) : String :=
  d ++ " = phi " ++ " ".intercalate (ops.map fun (v, b) => s!"({v} block{b})") ++ ";"

/-! ## Function texts and the rebuild of an inlined call -/

/-- A function's text: its first line (with its `\n`) and its blocks, each its id and its statement lines (without the
    indentation and the `\n`). -/
structure FuncText where
  head : String
  blocks : Array (Nat × Array String)
  deriving Repr, Inhabited

def FuncText.parse (text : String) : Except String FuncText := do
  let ls ← linesOf text
  let head :: rest := ls | throw "an empty function text"
  let mut blocks : Array (Nat × Array String) := #[]
  for l in rest do
    if l.startsWith "    block" && l.endsWith ":\n" then
      let some n := (sDropEnd (sDrop l 9) 2).toNat? | throw s!"a block line {sDropEnd l 1}"
      blocks := blocks.push (n, #[])
    else if l.startsWith "        " then
      let some (b, ss) := blocks.back? | throw "a statement before the first block"
      blocks := blocks.pop.push (b, ss.push (sDropEnd (sDrop l 8) 1))
    else unless l == "\n" || l == "}\n" do throw s!"an unexpected line {sDropEnd l 1}"
  return { head, blocks }

def FuncText.write (f : FuncText) : String := Id.run do
  let mut out := f.head
  let mut first := true
  for (b, ss) in f.blocks do
    unless first do out := out ++ "\n"
    first := false
    out := out ++ s!"    block{b}:\n"
    for s in ss do out := out ++ "        " ++ s ++ "\n"
  return out ++ "}\n"

/-- The place of block `b` in the function's layout. -/
def FuncText.blockAt (f : FuncText) (b : Nat) : Except String Nat :=
  match f.blocks.findIdx? (·.1 == b) with
  | some i => pure i
  | none => throw s!"no block{b}"

/-- Every value reference `v<n>` the substitution maps replaced, in every line. -/
def FuncText.substitute (f : FuncText) (subst : Nat → Option String) : Except String FuncText := do
  let blocks ← f.blocks.mapM fun (b, ss) => do
    return (b, ← ss.mapM fun s => mapRefs s (fun v => (subst v).getD s!"v{v}") (fun n => some s!"block{n}"))
  return { f with blocks }

/-- The blocks the last line of a block refers to, each once, in order. -/
def succs (ss : Array String) : List Nat :=
  ((blockRefsGo none (ss.back?.getD "").toList #[]).toList).foldl (fun acc b => if acc.contains b then acc else acc ++ [b]) []

/-- The array without its element `i`. -/
def dropAt {α : Type} (xs : Array α) (i : Nat) : Array α := xs.extract 0 i ++ xs.extract (i + 1) xs.size

/-- From the phi at line `i` of the block at place `bi` down: a phi whose operands other than itself are all one text is deleted and
    every reference to it in the function replaced by that text. -/
partial def FuncText.simplifyPhis (f : FuncText) (bi i : Nat) : Except String FuncText := do
  let (b, ss) := f.blocks[bi]!
  match ss[i]? >>= parsePhi with
  | none => pure f
  | some (d, ops) =>
    let own := (d.splitOn ".").headD d
    match (ops.map (·.1)).filter (· != own) with
    | x :: xs =>
      if xs.all (· == x) then
        let some n := (sDrop own 1).toNat? | throw s!"a phi that defines {own}"
        let f := { f with blocks := f.blocks.set! bi (b, dropAt ss i) }
        (← f.substitute fun v => if v == n then some x else none).simplifyPhis bi i
      else f.simplifyPhis bi (i + 1)
    | [] => f.simplifyPhis bi (i + 1)

/-- In block `b`'s phis, the incoming block `frm` replaced by `to` (dropped if `none`); then its phis simplified
    (`simplifyPhis`). -/
def FuncText.repairPhis (f : FuncText) (b frm : Nat) (to : Option Nat) : Except String FuncText := do
  let bi ← f.blockAt b
  let (_, ss) := f.blocks[bi]!
  let mut ss := ss
  let mut i := 0
  let mut phis := true
  while phis && i < ss.size do
    match parsePhi ss[i]! with
    | none => phis := false
    | some (d, ops) =>
      let ops := ops.filterMap fun (v, bb) => if bb != frm then some (v, bb) else to.map (v, ·)
      ss := ss.set! i (writePhi d ops)
      i := i + 1
  ({ f with blocks := f.blocks.set! bi (b, ss) } : FuncText).simplifyPhis bi 0

/-- An inlined call as the compiler records it (`SITE`): the callee; the block and the statement line (from 0, phis counted)
    of the call in the caller before the site; the shape; the runs of callee blocks and values copied (`[c, n, len]`: callee
    id `c + i` is caller id `n + i` for `i < len`); the block that takes the rest of the call's block; the callee's return
    blocks, in the order of the result phis' operands; and the text each result of the call stands for after the site. -/
structure Site where
  callee : String
  block : Nat
  index : Nat
  shape : String
  blocks : List (Nat × Nat × Nat)
  values : List (Nat × Nat × Nat)
  cont : Option Nat
  returns : List Nat
  results : List String
  deriving Repr, DecidableEq, Inhabited

/-- The pairs of a list of runs. -/
def runsOf (rs : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  rs.flatMap fun (c, n, len) => (List.range len).map fun i => (c + i, n + i)

/-- The block id of the continuation of a callee that never returns: it is built and then deleted. -/
def noCont : Nat := 4294967295

/-- The blocks of `f` reachable from its first block through the block references of each block's last line. -/
partial def reachable (f : FuncText) (work : List Nat) (seen : List Nat) : Except String (List Nat) :=
  match work with
  | [] => pure seen
  | b :: rest =>
    if seen.contains b then reachable f rest seen
    else do
      let bi ← f.blockAt b
      reachable f (succs f.blocks[bi]!.2 ++ rest) (b :: seen)

/-- The caller's text after the inlined call `site`, from its text before and the callee's text. -/
def rebuild (caller callee : String) (site : Site) : Except String String := do
  let f ← FuncText.parse caller
  let g ← FuncText.parse callee
  let bi ← f.blockAt site.block
  let some call := f.blocks[bi]!.2[site.index]? | throw s!"no line {site.index} in block{site.block}"
  let (defs, rest) :=
    if !call.startsWith "call " then
      match call.splitOn " = " with
      | d :: r :: rs => (d, " = ".intercalate (r :: rs))
      | _ => ("", call)
    else ("", call)
  let pre := s!"call %{site.callee}"
  unless rest.startsWith pre && rest.endsWith ";" do throw s!"the line {call} is not a call of %{site.callee}"
  let args := splitOperands (sDropEnd (sDrop rest pre.length) 1)
  let defs := if defs.startsWith "(" then (sDropEnd (sDrop defs 1) 1).splitOn ", " else if defs.isEmpty then [] else [defs]
  let res ← defs.mapM fun d => do
    match d.splitOn "." with
    | v :: ty :: tys =>
      let some n := (sDrop v 1).toNat? | throw s!"a call result {d}"
      pure (n, ".".intercalate (ty :: tys))
    | _ => throw s!"a call result {d}"
  let params := (valueRefsGo none ("(".intercalate ((g.head.splitOn "(").drop 1)).toList #[]).toList
  unless params.length == args.length do throw s!"the call passes {args.length} arguments to {params.length} parameters"
  let vmap := runsOf site.values
  let bmap := runsOf site.blocks
  let copy (line : String) : Except String String :=
    mapRefs line
      (fun v => match params.findIdx? (· == v) with
        | some i => args[i]?
        | none => (vmap.lookup v).map (s!"v{·}"))
      (fun b => (bmap.lookup b).map (s!"block{·}"))
  let lineOf (bs : Array (Nat × Array String)) (i : Nat) : Array String := (bs[i]!).2
  let mut f := f
  let mut aliases := true
  match site.shape with
  | "remove" =>
    f := { f with blocks := f.blocks.set! bi (site.block, dropAt (lineOf f.blocks bi) site.index) }
  | "splice" =>
    let [(_, gs)] := g.blocks.toList | throw "splice of a callee with more than one block"
    let body ← (gs.pop).mapM copy
    let ss := lineOf f.blocks bi
    f := { f with blocks := f.blocks.set! bi (site.block, ss.extract 0 site.index ++ body ++ ss.extract (site.index + 1) ss.size) }
  | "splice_term" =>
    let [(_, gs)] := g.blocks.toList | throw "splice_term of a callee with more than one block"
    let body ← gs.mapM copy
    f := { f with blocks := f.blocks.set! bi (site.block, (lineOf f.blocks bi).extract 0 site.index ++ body) }
    aliases := false
  | "full" =>
    let some (g0, _) := g.blocks[0]? | throw "the callee has no block"
    let some e := bmap.lookup g0 | throw s!"the callee's first block{g0} is not copied"
    let c := site.cont.getD noCont
    let ss := lineOf f.blocks bi
    let post := ss.extract (site.index + 1) ss.size
    let mut copies : Array (Nat × Array String) := #[]
    for (b, n) in runsOf site.blocks do
      let gat ← g.blockAt b
      let lines ← (lineOf g.blocks gat).mapM fun l =>
        if (returnOperands l).isSome then pure s!"jump block{c};" else copy l
      copies := copies.push (n, lines)
    let mut phis : Array String := #[]
    if site.returns.length > 1 then
      for i in (List.range res.length).reverse do
        let ops ← site.returns.mapM fun r => do
          let gat ← g.blockAt r
          let some ret := (lineOf g.blocks gat).back? | throw s!"the callee's block{r} is empty"
          let some ops := returnOperands ret | throw s!"the callee's block{r} does not return"
          let some op := ops[i]? | throw s!"the callee's block{r} returns fewer values"
          let some r' := bmap.lookup r | throw s!"the callee's block{r} is not copied"
          pure (← copy op, r')
        let some (_, ty) := res[i]? | throw "a result phi without a result"
        let some t := site.results[i]? | throw "a result phi without a text"
        phis := phis.push (writePhi s!"{t}.{ty}" ops)
    let blocks := f.blocks.set! bi (site.block, ss.extract 0 site.index |>.push s!"jump block{e};")
    f := { f with blocks := blocks.extract 0 (bi + 1) ++ copies ++ #[(c, phis ++ post)] ++ blocks.extract (bi + 1) blocks.size }
    let cat := bi + 1 + copies.size
    for s in succs (lineOf f.blocks cat) do
      f ← f.repairPhis s site.block (some c)
    if site.cont.isNone then
      aliases := false
      let some (b0, _) := f.blocks[0]? | throw "the caller has no block"
      let reached ← reachable f [b0] []
      let mut dead : Array Nat := #[c]
      let mut k := 0
      while k < dead.size do
        let dat ← f.blockAt dead[k]!
        for s in succs (lineOf f.blocks dat) do
          if !reached.contains s && !dead.contains s then dead := dead.push s
        k := k + 1
      for d in dead do
        let dat ← f.blockAt d
        for s in succs (lineOf f.blocks dat) do
          if reached.contains s then f ← f.repairPhis s d none
      f := { f with blocks := f.blocks.filter fun (b, _) => !dead.contains b }
  | s => throw s!"no rebuild for the shape {s}"
  if aliases then
    unless site.results.length == res.length do throw "the site's results are not the call's"
    let subst := res.zip site.results |>.map fun ((r, _), t) => (r, t)
    f ← f.substitute fun v => subst.lookup v
  return f.write

end Fe.Sonatina.Stage3.Place.ModText
