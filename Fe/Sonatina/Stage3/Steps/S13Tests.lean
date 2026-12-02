import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why

/-!
# Tests of S13 (`s3/slice2/PLAN.md` §6 step 5)

At the interpreter: `S13.check` on the real record of FeConstant, FeScalarStore and FeERC20 as
corpus v14 writes them at `-O0` (`S13Tests/*.O0.sidecar.json`, sidecar version 7), both
sections, accepts; mutants made by editing the objects the reader builds from the record (the
record's `lowered` functions, or the functions of `source_ir`) are each rejected for the reason
they should be (`S13.why`, among them a pre-split object whose fixed memory limit is not the
output's); a hand-written pair with phis, and its mutants, as text; and the reader's own checks,
and what it rejects (a profile the compiler does not write, a snapshot that declares anything but
its function, a function or a section named twice).  The count over the whole `-O0` corpus is
`scripts/S13Count.lean`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Tests

open Lean Fe.Sonatina Fe.Sonatina.H

def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def path (n : String) : String := s!"Fe/Sonatina/Stage3/Steps/S13Tests/{n}.O0.sidecar.json"

/-- A fixture's text and the objects before and after the split. -/
def load (n : String) : IO (String × H.Object × H.Object) := do
  let text ← IO.FS.readFile (path n)
  match objectBefore text with
  | .ok (h, h') => pure (text, h, h')
  | .error e => fail s!"{n}: {e}"

/-- The functions of `S'` that are not `S`'s. -/
def changed (S S' : HSection) : List HFunc :=
  S'.module.funcs.filter fun f' => S.module.func? f'.name != some f'

def accepts (what : String) (h h' : H.Object) : IO Unit := do
  unless check h h' do fail s!"{what}: rejected: {repr (why h h')}"
  unless (why h h').isNone do fail s!"{what}: accepted, but `why` gives {repr (why h h')}"

def rejects (what cat : String) (h h' : H.Object) : IO Unit := do
  if check h h' then fail s!"{what}: accepted"
  match why h h' with
  | some (_, c, d) => unless c == cat do fail s!"{what}: rejected for `{c}` ({d}), not `{cat}`"
  | none => fail s!"{what}: rejected, but `why` gives nothing"

/-! ## The real records accept -/

#eval show IO Unit from do
  for (n, i, r) in [("FeConstant", 0, 5), ("FeScalarStore", 2, 6), ("FeERC20", 5, 11)] do
    let (_, h, h') ← load n
    let (ci, cr) := ((changed h.init h'.init).length, (changed h.runtime h'.runtime).length)
    unless ci == i && cr == r do fail s!"{n}: {ci} changed init and {cr} runtime functions"
    accepts n h h'

/-! ## Mutants of the real records -/

/-- `S` with the function named `n` replaced by `f`. -/
def replaceFunc (S : HSection) (n : String) (f : HFunc) : HSection :=
  { S with module := { S.module with funcs := S.module.funcs.map fun g => if g.name == n then f else g } }

/-- `S` with the first function satisfying `p` that `g` edits, edited. -/
def editFirst (S : HSection) (p : HFunc → Bool) (g : HFunc → Option HFunc) : Option HSection :=
  (S.module.funcs.findSome? fun f => if p f then (g f).map (f.name, ·) else none).map
    fun (n, f) => replaceFunc S n f

/-- `f` with the first block that `g` edits, edited. -/
def editBlock (f : HFunc) (g : HBlock → Option HBlock) : Option HFunc :=
  (f.blocks.findSome? fun b => (g b).map (b.id, ·)).map fun (id, b) =>
    { f with blocks := f.blocks.map fun c => if c.id == id then b else c }

/-- The function is not `other`'s. -/
def isChg (other : HSection) (f : HFunc) : Bool := other.module.func? f.name != some f

/-- The ids of the blocks `f'` has and `f` lacks. -/
def newIds (f f' : HFunc) : List Nat :=
  (f'.blocks.filter fun b => !f.blocks.any (·.id == b.id)).map (·.id)

def dropStmt (b : HBlock) : Option HBlock :=
  if b.body.isEmpty then none else some { b with body := b.body.tail }

/-- The mutants of a pair of objects at a section: what is edited, why `check` should reject it,
    and the edited pair.  `none` if the pair has no place for the edit. -/
def mutants (get : H.Object → HSection) (set : H.Object → HSection → H.Object) (h h' : H.Object) :
    List (String × String × Option (H.Object × H.Object)) :=
  let (S, S') := (get h, get h')
  let inRec (e : Option HSection) := e.map fun S₂ => (set h S₂, h')
  let inOut (e : Option HSection) := e.map fun S₂ => (h, set h' S₂)
  let wrongPred (f' : HFunc) : Option HFunc :=
    let ids := newIds ((S.module.func? f'.name).getD f') f'
    editBlock f' fun b =>
      if b.phis.any (·.incoming.any (ids.contains ·.2)) then
        some { b with phis := b.phis.map fun p => { p with
          incoming := p.incoming.map fun (o, q) => if ids.contains q then (o, 99999) else (o, q) } }
      else none
  let swapPreds (f' : HFunc) : Option HFunc :=
    let ids := newIds ((S.module.func? f'.name).getD f') f'
    let swappable (p : Phi) : Bool := match p.incoming with
      | [(o₁, _), (o₂, _)] => o₁ != o₂ && p.incoming.any (ids.contains ·.2)
      | _ => false
    editBlock f' fun b =>
      if b.phis.any swappable then
        some { b with phis := b.phis.map fun p => if swappable p then { p with incoming := match p.incoming with
          | [(o₁, q₁), (o₂, q₂)] => [(o₁, q₂), (o₂, q₁)]
          | inc => inc } else p }
      else none
  let swapSlots (b : HBlock) : Option HBlock :=
    match b.term with
    | .base (.br c nz z) => if nz == z then none else some { b with term := .base (.br c z nz) }
    | _ => none
  let newJumpElsewhere (f' : HFunc) : Option HFunc :=
    let ids := newIds ((S.module.func? f'.name).getD f') f'
    let entry := (f'.blocks.head?.map (·.id)).getD 0
    editBlock f' fun b => match b.term with
      | .base (.jump t) => if ids.contains b.id && t != entry then
          some { b with term := .base (.jump entry) } else none
      | _ => none
  let newStmt (f' : HFunc) : Option HFunc :=
    let ids := newIds ((S.module.func? f'.name).getD f') f'
    match f'.blocks.findSome? (·.body.head?) with
    | some s => editBlock f' fun b => if ids.contains b.id then some { b with body := [s] } else none
    | none => none
  let rotate (f' : HFunc) : Option HFunc :=
    match f'.blocks with
    | b :: bs@(_ :: _) => some { f' with blocks := bs ++ [b] }
    | _ => none
  let entryBody (f : HFunc) : Option HFunc :=
    match f.blocks with
    | b :: bs => (dropStmt b).map fun b₂ => { f with blocks := b₂ :: bs }
    | [] => none
  [("a statement dropped from a changed function of the record", "statements differ",
      inRec (editFirst S (isChg S') (editBlock · dropStmt))),
   ("a statement dropped from an unchanged function of the record", "statements differ",
      inRec (editFirst S (fun f => !isChg S' f) (editBlock · dropStmt))),
   ("a statement dropped from a changed function of the output", "statements differ",
      inOut (editFirst S' (isChg S) (editBlock · dropStmt))),
   ("a phi operand names a block that is no predecessor", "phis differ",
      inOut (editFirst S' (isChg S) wrongPred)),
   ("a phi's operands exchange their predecessors", "phis differ",
      inOut (editFirst S' (isChg S) swapPreds)),
   ("a branch's slots exchanged", "terminator differs",
      inOut (editFirst S' (isChg S) (editBlock · swapSlots))),
   ("a new block jumps to another block", "terminator differs",
      inOut (editFirst S' (isChg S) newJumpElsewhere)),
   ("a new block holds a statement", "new block has phis or statements",
      inOut (editFirst S' (isChg S) newStmt)),
   ("the entry block moved", "entry block differs",
      inOut (editFirst S' (isChg S) rotate)),
   ("a statement dropped from the entry block of the record", "statements differ",
      inRec (editFirst S (isChg S') entryBody)),
   ("a changed function renamed", "function not in the input",
      inOut (editFirst S' (isChg S) fun f => some { f with name := f.name ++ "_" })),
   ("the entry function", "entry", some (h, set h' { S' with entry := S'.entry ++ "_" })),
   ("a symbol", "symbols", some (h, set h' { S' with symbols := ("x", 0, 0) :: S'.symbols })),
   ("a struct type", "struct types", some (h, set h' { S' with
      module := { S'.module with structs := ("x", []) :: S'.module.structs } })),
   ("a fixed memory limit of the record that differs", "fixed limit",
      some (set h { S with module := { S.module with fixedLimit := some 0x100 } }, h')),
   ("no fixed memory limit of the record", "fixed limit",
      some (set h { S with module := { S.module with fixedLimit := none } }, h')),
   ("a fixed memory limit of the output that differs", "fixed limit",
      some (h, set h' { S' with module := { S'.module with fixedLimit := some 0x100 } })),
   ("a global of the output that the record lacks", "globals",
      some (h, set h' { S' with module := { S'.module with
        globals := ⟨"$x", .int 8, .int 0⟩ :: S'.module.globals } })),
   ("a global of the record that the output lacks", "globals",
      some (set h { S with module := { S.module with globals := [⟨"$x", .int 8, .int 0⟩] } }, h')),
   ("a global whose initializer differs", "globals",
      some (set h { S with module := { S.module with globals := [⟨"$x", .int 8, .int 0⟩] } },
        set h' { S' with module := { S'.module with globals := [⟨"$x", .int 8, .int 1⟩] } })),
   ("a global whose type differs", "globals",
      some (set h { S with module := { S.module with globals := [⟨"$x", .int 8, .int 0⟩] } },
        set h' { S' with module := { S'.module with globals := [⟨"$x", .int 16, .int 0⟩] } }))]

/-- Every mutant of `n`'s section is rejected for its reason. -/
def mutantsReject (n : String) (sec : String) (get : H.Object → HSection)
    (set : H.Object → HSection → H.Object) : IO Unit := do
  let (_, h, h') ← load n
  for (what, cat, m) in mutants get set h h' do
    let some (h₂, h'₂) := m | fail s!"{n} {sec}: no place for `{what}`"
    rejects s!"{n} {sec}: {what}" cat h₂ h'₂

#eval show IO Unit from do
  for n in ["FeConstant", "FeScalarStore", "FeERC20"] do
    mutantsReject n "runtime" (·.runtime) fun o S => { o with runtime := S }
  for n in ["FeScalarStore", "FeERC20"] do
    mutantsReject n "init" (·.init) fun o S => { o with init := S }

/-! ## A hand-written pair with a phi -/

/-- `f`: `block0` branches to `block3` or `block2`, which jumps to `block3`, where a phi joins
    `v0` and `v1`: the edge from `block0` to `block3` is critical. -/
def pre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block3 block2;

    block2:
        v1.i256 = add v0 1.i256;
        jump block3;

    block3:
        v2.i256 = phi (v0 block0) (v1 block2);
        return v2;
}
"

/-- `pre` split: `block4` on the edge from `block0` to `block3`. -/
def post : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block4 block2;

    block2:
        v1.i256 = add v0 1.i256;
        jump block3;

    block4:
        jump block3;

    block3:
        v2.i256 = phi (v0 block4) (v1 block2);
        return v2;
}
"

def secOf (text : String) : HSection :=
  match H.Parse.parseModule text with
  | .ok m => { module := m, entry := "f", symbols := [] }
  | .error e => panic! e

/-- The check on `pre` and a text of the output, in both sections. -/
def pair (preText postText : String) : H.Object × H.Object :=
  (⟨secOf preText, secOf preText⟩, ⟨secOf postText, secOf postText⟩)

def acceptsText (what preText postText : String) : IO Unit :=
  let (h, h') := pair preText postText
  accepts what h h'

def rejectsText (what cat preText postText : String) : IO Unit :=
  let (h, h') := pair preText postText
  rejects what cat h h'

#eval show IO Unit from do
  acceptsText "pre, post" pre post
  acceptsText "pre, pre" pre pre
  rejectsText "output is the split's input with a stray block" "new block has no one input predecessor"
    pre (post.replace "br v0 block4 block2" "br v0 block3 block2")
  -- A phi with no operand for the new block has no run: the check, which reads the operands the
  -- output has, accepts it.
  acceptsText "phi operand from the old predecessor, none from the new block" pre
    (post.replace "(v0 block4)" "(v0 block0)")
  rejectsText "phi operand from the other block" "phis differ"
    pre (post.replace "(v0 block4) (v1 block2)" "(v0 block2) (v1 block2)")
  rejectsText "phi operands exchange blocks" "phis differ"
    pre (post.replace "(v0 block4) (v1 block2)" "(v1 block4) (v0 block2)")
  rejectsText "phi operand from a block that does not exist" "phis differ"
    pre (post.replace "(v0 block4)" "(v0 block9)")
  rejectsText "branch slots exchanged" "terminator differs"
    pre (post.replace "br v0 block4 block2" "br v0 block2 block4")
  rejectsText "branch slot retargeted" "terminator differs"
    pre (post.replace "br v0 block4 block2" "br v0 block4 block3")
  rejectsText "new block jumps elsewhere" "terminator differs"
    pre (post.replace "block4:\n        jump block3;" "block4:\n        jump block2;")
  rejectsText "new block holds a statement" "new block has phis or statements"
    pre (post.replace "block4:\n        jump block3;" "block4:\n        v3.i256 = add v0 2.i256;\n        jump block3;")
  rejectsText "statement changed" "statements differ"
    pre (post.replace "add v0 1.i256" "add v0 2.i256")
  rejectsText "terminator of an old block changed" "new block has no one input predecessor"
    pre (post.replace "jump block3;\n\n    block4" "jump block4;\n\n    block4")
  rejectsText "return changed" "terminator differs"
    pre (post.replace "return v2" "return v0")
  rejectsText "parameters changed" "parameters differ"
    pre (post.replace "(v0.i256)" "(v0.i256, v7.i256)")
  rejectsText "phi type changed" "phis differ"
    pre (post.replace "v2.i256 = phi" "v2.i1 = phi")
  -- the same, with the record's side edited
  rejectsText "pre: statement changed" "statements differ"
    (pre.replace "add v0 1.i256" "add v0 3.i256") post
  rejectsText "pre: phi operand changed" "phis differ"
    (pre.replace "(v0 block0)" "(v1 block0)") post
  rejectsText "pre: branch slot changed" "terminator differs"
    (pre.replace "br v0 block3 block2" "br v0 block2 block2") post

/-! ## The reader -/

/-- A section's record and its `source_ir` section. -/
def preOf (text sec : String) : Except String (PreSteps × HSection) := do
  let json ← Json.parse text
  let sections ← json.getObjValAs? (Array Json) "sections"
  let some s := sections.find? (·.getObjValAs? String "name" == .ok sec) | throw "no section"
  let h' ← H.Parse.objectOfSidecar text
  let S' := if sec == "init" then h'.init else h'.runtime
  let pre ← parsePreSteps (← (← s.getObjVal? "lowering").getObjVal? "pre_machine_steps")
  return (pre, S')

def errors (what : String) (r : Except String α) : IO Unit :=
  match r with
  | .ok _ => fail s!"{what}: read"
  | .error _ => pure ()

/-- `r` is an error whose message contains `sub`. -/
def errorsWith (what sub : String) (r : Except String α) : IO Unit :=
  match r with
  | .ok _ => fail s!"{what}: read"
  | .error e => unless (e.splitOn sub).length > 1 do fail s!"{what}: the error `{e}` lacks `{sub}`"

/-- The field `k` of the object `j` edited by `f`. -/
def modObj (k : String) (f : Json → Json) (j : Json) : Json := j.setObjVal! k (f (j.getObjValD k))

/-- The element `i` of the array `j` edited by `f`. -/
def modIdx (i : Nat) (f : Json → Json) : Json → Json
  | .arr xs => .arr (xs.modify i f)
  | j => j

/-- The array `j` with its first element once more. -/
def dupFirst : Json → Json
  | .arr xs => .arr (xs ++ xs.extract 0 1)
  | j => j

def modStr (f : String → String) : Json → Json
  | .str s => .str (f s)
  | j => j

/-- The sidecar `j` with the record of section `sec` edited by `f`. -/
def editRecord (sec : String) (f : Json → Json) : Json → Json :=
  modObj "sections" fun
    | .arr ss => .arr (ss.map fun s =>
        if s.getObjValAs? String "name" == .ok sec then modObj "lowering" (modObj "pre_machine_steps" f) s
        else s)
    | j => j

/-- The text of the first snapshot of the record's `lowered`, and of the first function the step
    lists, edited by `f`. -/
def editLowered (f : String → String) : Json → Json := modObj "lowered" (modIdx 0 (modObj "text" (modStr f)))
def editChanged (f : String → String) : Json → Json :=
  modObj "passes" (modIdx 0 (modObj "steps" (modIdx 0 (modObj "funcs"
    (modIdx 0 (modObj "out" (modObj "text" (modStr f))))))))

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  -- version 7 only, and the record must be there
  errors "version 6" (objectBefore (text.replace "\"version\": 7" "\"version\": 6"))
  errors "no record" (objectBefore (text.replace "\"pre_machine_steps\"" "\"pre_machine_steps_\""))
  let .ok (pre, S') := preOf text "runtime" | fail "FeConstant: no record"
  unless pre.lowered.length == 52 && pre.changed.length == 5 do
    fail s!"FeConstant runtime: {pre.lowered.length} lowered, {pre.changed.length} changed"
  unless (pre.before S').isOk do fail "FeConstant runtime: the record does not fit the section"
  -- a record that is not of the section
  let c := pre.changed.head!
  errors "an output that is not the section's function"
    (pre.before (replaceFunc S' c.name { c with rets := .unit :: c.rets }))
  let noLowered : PreSteps := { pre with lowered := pre.lowered.filter (·.name != c.name) }
  errors "a changed function with no lowered text" (noLowered.before S')
  let lacking : PreSteps :=
    { lowered := pre.lowered.drop 1
      changed := pre.changed.filter fun f => f.name != pre.lowered[0]!.name }
  errors "a function of the section the record lacks" (lacking.before S')
  let u := (pre.lowered.filter fun f => !pre.changed.any (·.name == f.name)).head!
  let differs : PreSteps := { pre with lowered := pre.lowered.map fun f =>
    if f.name == u.name then { f with rets := .unit :: f.rets } else f }
  errors "an unchanged function that differs" (differs.before S')
  -- the pre-split section is the record's lowered functions
  let .ok S := pre.before S' | fail "unreachable"
  unless S.module.funcs.length == pre.lowered.length && S.module.funcs.all pre.lowered.contains do
    fail "the section before the split is not the record's `lowered`"
  -- a section with two functions of one name
  errorsWith "two functions of one name in source_ir" "a function twice"
    (pre.before { S' with module := { S'.module with funcs := S'.module.funcs ++ S'.module.funcs.take 1 } })

/-! ## The reader is strict -/

/-- Top-level declarations a snapshot, which is one function, does not have, each with a name for
    the error; `types` are a section's own struct type lines. -/
def otherDecls (types : List String) : List (String × String) :=
  [("a target", "target = \"evm-ethereum-osaka\"\n"),
   ("a fixed memory limit", "evm_fixed_memory_limit = 0x0\n"),
   ("a target and a limit", "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"),
   ("a struct type", "type @Bogus = {i256};\n"),
   ("the section's struct types", String.intercalate "\n" types ++ "\n"),
   ("an enum", "type @e = enum {\n    #a,\n};\n"),
   ("a global", "global private const [i64; 1] $g = [0];\n"),
   ("a declare", "declare external %f(i256) -> i256;\n"),
   ("an object", "object @o {\n    section init {\n        entry %f;\n    }\n}\n")]

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let read (f : Json → Json) : Except String (H.Object × H.Object) :=
    objectBefore (editRecord "runtime" f json).compress
  -- the record reads unedited, and with the profile of either optimized build
  unless (read id).isOk do fail "FeConstant: the unedited record is not read"
  for p in ["off", "size", "speed"] do
    unless (read (modObj "profile" fun _ => .str p)).isOk do fail s!"profile {p}: not read"
  -- a profile the compiler does not write
  for p in ["", "Off", "on", "not-a-profile"] do
    errorsWith s!"profile {p}" "the profile is" (read (modObj "profile" fun _ => .str p))
  errors "profile not a string" (read (modObj "profile" fun _ => .num 0))
  -- a snapshot, in `lowered` or the step's outputs, is a function and nothing else: it declares no
  -- target, fixed memory limit, struct type (the section's own too), enum, global, `declare` or
  -- object, before its function or after it
  let source := ((json.getObjValD "sections").getArrVal? 1 |>.toOption.getD .null).getObjValD "lowering"
  let types := ((source.getObjValAs? String "source_ir").toOption.getD "").splitOn "\n"
    |>.filter (·.startsWith "type ")
  unless !types.isEmpty do fail "FeConstant runtime: no types"
  for (where_, edit) in [("lowered", editLowered), ("step output", editChanged)] do
    for (what, decl) in otherDecls types do
      errorsWith s!"{where_}: {what}" "declares functions only" (read (edit (decl ++ ·)))
      errorsWith s!"{where_}: {what} after the function" "declares functions only"
        (read (edit (· ++ decl)))
    -- a snapshot of no function, or of two
    let other := "\nfunc private %other() {\n    block0:\n        evm_stop;\n}\n"
    errorsWith s!"{where_}: no function" "not one function" (read (edit fun _ => ""))
    errorsWith s!"{where_}: two functions" "not one function" (read (edit (· ++ other)))
  -- a function twice in the record, in `lowered` or in the step
  errorsWith "lowered twice" "a function twice" (read (modObj "lowered" dupFirst))
  errorsWith "step output twice" "a function twice"
    (read (modObj "passes" (modIdx 0 (modObj "steps" (modIdx 0 (modObj "funcs" dupFirst))))))
  -- a section twice in the sidecar
  errorsWith "a section twice" "a section twice"
    (objectBefore (modObj "sections" dupFirst json).compress)

/-! ## The sidecar readers are strict

What `H.Parse.objectOfSidecar` (the handover object: `source_ir`, the object declarations) and
`Parse.parseSidecar` (`machine_ir`, the record of machine steps) reject, on FeConstant's sidecar
edited in one place each, and the edit that does not make a difference, which reads.  The texts
of `H/Tests.lean` are the same rejections one by one. -/

/-- `s` with the first `pat` replaced by `rep`. -/
def replaceFirst (s pat rep : String) : String :=
  match s.splitOn pat with
  | a :: rest@(_ :: _) => a ++ rep ++ pat.intercalate rest
  | _ => s

/-- `s` with its first function twice. -/
def dupFirstFunc (s : String) : String :=
  match s.splitOn "\nfunc " with
  | pre :: f :: rest => "\nfunc ".intercalate (pre :: f :: f :: rest)
  | _ => s

/-- The sidecar `j` with the key `key` of the lowering of section `sec` edited by `f`. -/
def editLowering (sec key : String) (f : Json → Json) : Json → Json :=
  modObj "sections" fun
    | .arr ss => .arr (ss.map fun s =>
        if s.getObjValAs? String "name" == .ok sec then modObj "lowering" (modObj key f) s else s)
    | j => j

/-- The object `j` without the key `k`. -/
def dropKey (k : String) (j : Json) : Json :=
  match j.getObj? with
  | .ok kvs => Json.mkObj (kvs.toList.filter (·.1 != k))
  | .error _ => j

/-- The sidecar `j` with section `sec` edited by `f`. -/
def editSection (sec : String) (f : Json → Json) : Json → Json :=
  modObj "sections" fun
    | .arr ss => .arr (ss.map fun s => if s.getObjValAs? String "name" == .ok sec then f s else s)
    | j => j

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let tgt := "target = \"evm-ethereum-osaka\""
  let obj (j : Json) : Except String Unit := (H.Parse.objectOfSidecar j.compress).map fun _ => ()
  let side (j : Json) : Except String Unit :=
    (Fe.Sonatina.Parse.parseSidecar j.compress).map fun _ => ()
  -- `f` applied to the text of the init section's `source_ir`, or `machine_ir`
  let src (f : String → String) := obj (editLowering "init" "source_ir" (modStr f) json)
  let mach (f : String → String) := side (editLowering "init" "machine_ir" (modStr f) json)
  unless (obj json).isOk && (side json).isOk do fail "FeConstant: not read"
  let func := "\nfunc "
  -- the error of an object block in the text: H's reader has no object to read, the machine IR's
  -- reader reads the declaration of one and rejects it in a section's text
  for (what, read, objSub) in [("source_ir", src, "unsupported declaration"),
      ("machine_ir", mach, "declares the object")] do
    -- the target: the corpus's, with the `;` of older writers; no other, none, or not first
    unless (read (replaceFirst · tgt (tgt ++ ";"))).isOk do fail s!"{what}: the target with a `;`"
    errorsWith s!"{what}: another target" "unsupported target"
      (read (replaceFirst · tgt "target = \"evm-ethereum-cancun\""))
    errorsWith s!"{what}: no target" "target line" (read (replaceFirst · (tgt ++ "\n") ""))
    errorsWith s!"{what}: a second target" "not the module's first"
      (read (replaceFirst · func s!"\n{tgt}{func}"))
    -- a `declare`
    errorsWith s!"{what}: a declare" "declare is not supported"
      (read (replaceFirst · func s!"\ndeclare external %f(i256) -> i256;{func}"))
    -- a function twice
    errorsWith s!"{what}: a function twice" "a function twice" (read dupFirstFunc)
    -- globals and enums: in the form the corpus has, they read; in another, or open, not
    let g := "global private const [i64; 1] $g = [0];"
    unless (read (replaceFirst · func s!"\n{g}{func}")).isOk do fail s!"{what}: a global"
    errorsWith s!"{what}: a public global" "unsupported global"
      (read (replaceFirst · func s!"\nglobal public const [i64; 1] $g = [0];{func}"))
    errorsWith s!"{what}: a global twice" "a global twice"
      (read (replaceFirst · func s!"\n{g}\n{g}{func}"))
    let e := "type @e = enum {\n    #a,\n    #b(i256),\n};"
    unless (read (replaceFirst · func s!"\n{e}{func}")).isOk do fail s!"{what}: an enum"
    errorsWith s!"{what}: an open enum" "bad enum variant"
      (read (replaceFirst · func s!"\ntype @e = enum \{\n    #a,{func}"))
    errorsWith s!"{what}: an enum of a struct's name" "a type twice"
      (read (replaceFirst · func s!"\ntype @layout_0 = enum \{\n    #a,\n};{func}"))
    -- a struct type with more on its line, a function header with other linkage, a block twice
    errorsWith s!"{what}: a struct type with more" "unsupported type declaration"
      (read (replaceFirst · "type @layout_0 = {i256};" "type @layout_0 = {i256} x;"))
    errorsWith s!"{what}: a packed struct type" "unsupported type declaration"
      (read (replaceFirst · "type @layout_0 = {i256};" "type @layout_0 = <{i256}>;"))
    errorsWith s!"{what}: public linkage" "unsupported function hints or linkage"
      (read (replaceFirst · "func private " "func public "))
    errorsWith s!"{what}: a parameter with an attribute the corpus lacks" "unsupported parameter attributes"
      (read (replaceFirst · "() {" "(byval v0.i256) {"))
    errorsWith s!"{what}: a block twice" "a block twice"
      (read (replaceFirst · "\n    block0:\n" "\n    block0:\n        jump block0;\n    block0:\n"))
    -- the types are the text's own: a function that names an enum, a struct that holds one or a
    -- name no struct of the text has, and a struct field of a type it does not declare; and a
    -- text declares no object
    let named (ty : String) :=
      s!"\ntype @e = enum \{\n    #a,\n};\ntype @h = \{@e};\ntype @e2 = \{i256};\nfunc private %g(v0.{ty}) \{\n    block0:\n        evm_stop;\n}{func}"
    unless (read (replaceFirst · func (named "i256"))).isOk do fail s!"{what}: an enum no function names"
    unless (read (replaceFirst · func (named "@e2"))).isOk do fail s!"{what}: a struct named like the enum's"
    for ty in ["@e", "*@e", "@h", "[@h; 2]", "objref<@h>"] do
      errorsWith s!"{what}: a function that names {ty}" "holds an enum"
        (read (replaceFirst · func (named ty)))
    errorsWith s!"{what}: a function that names an undeclared struct" "not a struct of the text"
      (read (replaceFirst · func (named "*@Ghost")))
    errorsWith s!"{what}: a struct field of an undeclared type" "does not declare"
      (read (replaceFirst · "type @layout_0 = {i256};" "type @layout_0 = {@ghost};"))
    errorsWith s!"{what}: an object" objSub
      (read (replaceFirst · func s!"\nobject @o \{\n    section init \{\n        entry %f;\n    }\n}{func}"))
  -- a `sym_addr` of a global the text declares, and of one it does not
  let sym := "sym_addr &FeConstant_runtime"
  let addrOfG (t : String) := replaceFirst (replaceFirst t sym "sym_addr $g") func
    s!"\nglobal private const [i64; 1] $g = [0];{func}"
  unless (src addrOfG).isOk do fail "the address of a declared global: not read"
  errorsWith "the address of an undeclared global" "is not a global of the module"
    (src (replaceFirst · sym "sym_addr $g"))
  errorsWith "the size of an undeclared global" "is not a global of the module"
    (src (replaceFirst · sym "sym_size $g"))
  -- a symbol twice in a section's table (`lookup` finds the first)
  let symbols := ((json.getObjValD "sections").getArrVal? 0 |>.toOption.getD .null).getObjValD "symbols"
  unless symbols.getArrVal? 0 |>.isOk do fail "FeConstant init: no symbols"
  let symTwice := editSection "init" (modObj "symbols" dupFirst) json
  errorsWith "a symbol twice" "a symbol twice" (obj symTwice)
  errorsWith "a symbol twice (machine IR's reader)" "a symbol twice" (side symTwice)
  -- a snapshot of the record of machine steps is a function and nothing else
  let snap (f : String → String) :=
    side (editLowering "runtime" "machine_steps" (modObj "lowered" (modIdx 0 (modObj "text" (modStr f)))) json)
  unless (snap id).isOk do fail "machine_steps: the unedited snapshot is not read"
  for (what, decl) in otherDecls ["type @layout_0 = {i256};"] do
    errorsWith s!"machine_steps: {what}" "declares functions only" (snap (decl ++ ·))
    errorsWith s!"machine_steps: {what} after the function" "declares functions only" (snap (· ++ decl))
  -- a snapshot of no function, or of two (`parseFuncSnap`)
  errorsWith "machine_steps: a snapshot of no function" "not one function" (snap fun _ => "")
  errorsWith "machine_steps: a snapshot of two functions" "not one function"
    (snap (· ++ "\nfunc private %other() {\n    block0:\n        evm_stop;\n}\n"))
  -- object sections in the object declarations of `ir`: an `include`, a second entry, none, a
  -- directive without its sigil
  let entry := "        entry %contract_runtime_root_FeConstant;\n"
  unless (((json.getObjValAs? String "ir").toOption.getD "").splitOn entry).length == 2 do
    fail "FeConstant: the object declaration changed"
  let inIr (rep : String) := modObj "ir" (modStr (·.replace entry rep)) json
  for (what, rep, sub) in [("an include", entry ++ "        include %f;\n", "include is not supported"),
      ("a second entry", entry ++ entry, "a second entry"), ("no entry", "", "has no entry"),
      ("an entry without its %", "        entry contract_runtime_root_FeConstant;\n", "expected %name"),
      ("an entry with a ;;", entry.replace ";" ";;", "expected %name")] do
    errorsWith s!"{what} in the object" sub (obj (inIr rep))
    errorsWith s!"{what} in the object (machine IR's reader)" sub (side (inIr rep))
  -- the embed of the init section: another one reads; its name twice, a name or a section without
  -- its sigil, a second `;`, and none, do not
  let embed := "        embed .runtime as &FeConstant_runtime;\n"
  unless (((json.getObjValAs? String "ir").toOption.getD "").splitOn embed).length == 2 do
    fail "FeConstant: the embed changed"
  let inIrEmbed (rep : String) := modObj "ir" (modStr (·.replace embed rep)) json
  let more := embed ++ "        embed .init as &FeConstant_init;\n"
  unless (obj (inIrEmbed more)).isOk && (side (inIrEmbed more)).isOk do fail "a second embed: not read"
  for (what, rep, sub) in [("an embed twice", embed ++ embed, "an embed twice"),
      ("an embed named twice", more.replace "&FeConstant_init" "&FeConstant_runtime", "an embed twice"),
      ("an embed name without its &", embed.replace "&" "", "expected &name"),
      ("an embed name with a %", embed.replace "&" "%", "expected &name"),
      ("an embedded section without its .", embed.replace ".runtime" "runtime", "expected .name"),
      ("an embed with a ;;", embed.replace ";" ";;", "expected &name"),
      ("an embed without its ;", embed.replace ";" "", "without `;`")] do
    errorsWith s!"{what} in the object" sub (obj (inIrEmbed rep))
    errorsWith s!"{what} in the object (machine IR's reader)" sub (side (inIrEmbed rep))
  -- a section twice in the object declarations of `ir`, and in the sidecar
  let runtime := "    section runtime {\n        entry %contract_runtime_root_FeConstant;\n    }\n"
  unless (((json.getObjValAs? String "ir").toOption.getD "").splitOn runtime).length == 2 do
    fail "FeConstant: the object declaration changed"
  let twice := modObj "ir" (modStr fun ir => ir.replace runtime (runtime ++ runtime)) json
  errorsWith "a section twice in the object" "a section twice" (obj twice)
  errorsWith "a section twice in the object (machine IR's reader)" "a section twice" (side twice)
  errorsWith "a section twice in the sidecar" "a section twice"
    (obj (modObj "sections" dupFirst json))
  errorsWith "a section twice in the sidecar (machine IR's reader)" "a section twice"
    (side (modObj "sections" dupFirst json))
  -- the profile of the record of machine steps, which the machine IR's reader reads
  let prof (p : Json) :=
    side (editLowering "runtime" "machine_steps" (modObj "profile" fun _ => p) json)
  for p in ["off", "size", "speed"] do
    unless (prof (.str p)).isOk do fail s!"profile {p}: not read"
  for p in ["", "Off", "on", "default", "not-a-profile"] do
    errorsWith s!"profile {p}" "the profile is" (prof (.str p))
  errors "a profile that is not a string" (prof (.num 0))
  -- a snapshot of a step's output in the record of machine steps (`machine_steps`, which at `-O0`
  -- has no step) is a function and nothing else, and one
  let real ← IO.FS.readFile "Fe/Sonatina/Steps/SccpPruneTests/real_is_null_O1.sidecar.json"
  let .ok realJson := Json.parse real | fail "real_is_null_O1: not JSON"
  let stepOut (f : String → String) :=
    side (editLowering "runtime" "machine_steps" (modObj "passes" (modIdx 0 (modObj "steps"
      (modIdx 0 (modObj "funcs" (modIdx 0 (modObj "out" (modObj "text" (modStr f))))))))) realJson)
  unless (stepOut id).isOk do fail "machine_steps: the unedited step output is not read"
  for (what, decl) in otherDecls ["type @layout_0 = {i256};"] do
    errorsWith s!"machine_steps step output: {what}" "declares functions only" (stepOut (decl ++ ·))
    errorsWith s!"machine_steps step output: {what} after the function" "declares functions only"
      (stepOut (· ++ decl))
  errorsWith "machine_steps step output: no function" "not one function" (stepOut fun _ => "")
  errorsWith "machine_steps step output: two functions" "not one function"
    (stepOut (· ++ "\nfunc private %other() {\n    block0:\n        evm_stop;\n}\n"))
  -- keys the writer does not write, in the sidecar, a section, a lowering or a symbol of a table,
  -- and keys it always writes, missing
  let extra (j : Json) : Json := j.setObjVal! "extra" (.num 1)
  for (what, j', sub) in [("the sidecar", extra json, "sidecar: unknown key extra"),
      ("a section", editSection "runtime" extra json, "section: unknown key extra"),
      ("a lowering", editSection "runtime" (modObj "lowering" extra) json, "lowering: unknown key extra"),
      ("a symbol", editSection "init" (modObj "symbols" (modIdx 0 extra)) json, "symbol: unknown key extra"),
      ("a section without its bytecode", editSection "init" (dropKey "bytecode") json, "no key bytecode"),
      ("a lowering without fixed_slot_spills",
        editSection "init" (modObj "lowering" (dropKey "fixed_slot_spills")) json, "no key fixed_slot_spills"),
      ("a lowering without pre_machine_steps",
        editSection "runtime" (modObj "lowering" (dropKey "pre_machine_steps")) json, "no key pre_machine_steps"),
      ("a symbol without its size", editSection "init" (modObj "symbols" (modIdx 0 (dropKey "size"))) json,
        "no key size")] do
    errorsWith what sub (obj j')
    errorsWith s!"{what} (machine IR's reader)" sub (side j')

/-! The keys of a lowering depend on the sidecar's version: 5 adds `machine_steps` to 4's, and 7
the placement record's `fixed_slot_spills` and `pre_machine_steps`. -/

#eval show IO Unit from do
  for (path, version) in [("Fe/Sonatina/Fixtures/FeConstant.sidecar.json", 4),
      ("Fe/Sonatina/Steps/SccpPruneTests/real_is_null_O1.sidecar.json", 5)] do
    let text ← IO.FS.readFile path
    let .ok json := Json.parse text | fail s!"{path}: not JSON"
    let obj (j : Json) : Except String Unit := (H.Parse.objectOfSidecar j.compress).map fun _ => ()
    let side (j : Json) : Except String Unit :=
      (Fe.Sonatina.Parse.parseSidecar j.compress).map fun _ => ()
    unless (obj json).isOk && (side json).isOk do fail s!"version {version}: not read"
    let withKey (k : String) := editSection "runtime" (modObj "lowering" (·.setObjVal! k (.num 1))) json
    for k in ["fixed_slot_spills", "pre_machine_steps"] do
      errorsWith s!"version {version}: {k}" s!"lowering: unknown key {k}" (obj (withKey k))
      errorsWith s!"version {version}: {k} (machine IR's reader)" s!"lowering: unknown key {k}" (side (withKey k))
    if version == 4 then
      errorsWith "version 4: machine_steps" "lowering: unknown key machine_steps" (obj (withKey "machine_steps"))
      errorsWith "version 4: machine_steps (machine IR's reader)" "machine_steps in a version 4 sidecar"
        (side (withKey "machine_steps"))
    else
      errorsWith "version 5: no machine_steps" "no key machine_steps"
        (obj (editSection "runtime" (modObj "lowering" (dropKey "machine_steps")) json))

end Fe.Sonatina.Stage3.Place.S13.Tests
