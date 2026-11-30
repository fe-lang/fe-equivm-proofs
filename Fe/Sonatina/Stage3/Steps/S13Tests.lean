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
and what it rejects (a profile the compiler does not write, a snapshot with types or a limit of
its own, a function or a section named twice).  The count over the whole `-O0` corpus is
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
      some (h, set h' { S' with module := { S'.module with fixedLimit := some 0x100 } }))]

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
  let pre ← parsePreSteps S' (← (← s.getObjVal? "lowering").getObjVal? "pre_machine_steps")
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

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let read (f : Json → Json) : Except String (H.Object × H.Object) :=
    objectBefore (editRecord "runtime" f json).compress
  let target := "target = \"evm-ethereum-osaka\"\n"
  -- the record reads unedited, and with the profile of either optimized build
  unless (read id).isOk do fail "FeConstant: the unedited record is not read"
  for p in ["off", "size", "speed"] do
    unless (read (modObj "profile" fun _ => .str p)).isOk do fail s!"profile {p}: not read"
  -- a profile the compiler does not write
  for p in ["", "Off", "on", "not-a-profile"] do
    errorsWith s!"profile {p}" "the profile is" (read (modObj "profile" fun _ => .str p))
  errors "profile not a string" (read (modObj "profile" fun _ => .num 0))
  -- a snapshot, in `lowered` or the step's outputs, that declares struct types or a fixed memory
  -- limit other than the section's (its own are accepted: the section has limit 0 and types)
  let source := ((json.getObjValD "sections").getArrVal? 1 |>.toOption.getD .null).getObjValD "lowering"
  let types := ((source.getObjValAs? String "source_ir").toOption.getD "").splitOn "\n"
    |>.filter (·.startsWith "type ")
  unless !types.isEmpty do fail "FeConstant runtime: no types"
  for (where_, edit) in [("lowered", editLowered), ("step output", editChanged)] do
    errorsWith s!"{where_}: a struct type" "struct types"
      (read (edit ("type @Bogus = {i256};\n" ++ ·)))
    errorsWith s!"{where_}: a limit" "fixed memory limit"
      (read (edit (target ++ "evm_fixed_memory_limit = 0x999\n" ++ ·)))
    unless (read (edit (target ++ "evm_fixed_memory_limit = 0x0\n" ++ ·))).isOk do
      fail s!"{where_}: the section's limit not read"
    unless (read (edit (String.intercalate "\n" types ++ "\n" ++ ·))).isOk do
      fail s!"{where_}: the section's types not read"
  -- a function twice in the record, in `lowered` or in the step
  errorsWith "lowered twice" "a function twice" (read (modObj "lowered" dupFirst))
  errorsWith "step output twice" "a function twice"
    (read (modObj "passes" (modIdx 0 (modObj "steps" (modIdx 0 (modObj "funcs" dupFirst))))))
  -- a section twice in the sidecar
  errorsWith "a section twice" "one name"
    (objectBefore (modObj "sections" dupFirst json).compress)

end Fe.Sonatina.Stage3.Place.S13.Tests
