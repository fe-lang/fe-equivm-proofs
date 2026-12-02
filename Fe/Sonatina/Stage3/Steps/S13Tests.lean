import Fe.Sonatina.Stage3.Place.Read
import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why

/-!
# Tests of S13 (`s3/slice2/PLAN.md` §6 step 5)

At the interpreter: `S13.check` on the real record of FeConstant, FeScalarStore and FeERC20 as
corpus v16 writes them at `-O0` (`S13Tests/*.O0.sidecar.json`, sidecar version 9), both
sections, accepts, and so does `Pre.check` on the record of the four passes before the split (no
step, and the object before `fold_fresh` is the one before the split); mutants made by editing the
objects the reader builds from the record (the record's `lowered` functions, or the functions of
`source_ir`) are each rejected for the reason they should be (`S13.why`, among them a pre-split
object whose fixed memory limit is not the output's); a hand-written pair with phis, and its
mutants, as text; and the reader's own checks, and what it rejects (version 8, a record with eight
or ten passes, the passes in another order, a kind that is unknown or a machine pass's, a step of
another kind than its pass (a `dead_slots` step outside `mem_cleanup`, a step of `mem_cleanup` of
another kind), two steps (but in `mem_cleanup`), a step of `mem_cleanup` that lists no function, a
step of `raw_memory_cleanup` at the profile `off`, `func_behavior`, facts, an output that is not the
section's function or a `lowered` text that differs from it, a profile the compiler does not write,
a snapshot that declares anything but its function, a snapshot of the first four passes that is not
of the right shape, a function whose text before `fold_fresh` the handover reader cannot read, a
function or a section named twice), and what it accepts (a function that two passes changed, texts
of the first four passes that the handover reader cannot read, a step of `raw_memory_cleanup` at
another profile, any number of steps in `mem_cleanup`).  WETH9 (`Place/Tests/WETH9.O0.sidecar.json`) has a
`keccak_words` step in each section: the reader reads it, `S13.check` accepts the split as before,
and `Pre.check` accepts the step (S11a, `S11a.checkUpdate`, which agrees with `S11a.check` of the
object before the pass and the one after it); mutants of the recorded step, which the reader
still reads, are refused with the reason `S11a.whyFunc` gives, which `Pre.why` reports.  The counts
over the whole corpus are `scripts/S13Count.lean` and `scripts/PreCount.lean`.
-/

namespace Fe.Sonatina.Stage3.Place.S13.Tests

open Lean Fe.Sonatina Fe.Sonatina.H

def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def path (n : String) : String := s!"Fe/Sonatina/Stage3/Steps/S13Tests/{n}.O0.sidecar.json"

/-- WETH9 at `-O0`, which `Place/Tests` has: a `keccak_words` step in each section. -/
def wethPath : String := "Fe/Sonatina/Stage3/Place/Tests/WETH9.O0.sidecar.json"

/-- The text of a sidecar file and the record of its four early passes, the object before the split
    and the object after it. -/
def loadFile (file : String) : IO (String × Pre.Rec × H.Object × H.Object) := do
  let text ← IO.FS.readFile file
  match objectsOf text with
  | .ok (r, h, h') => pure (text, r, h, h')
  | .error e => fail s!"{file}: {e}"

/-- A fixture's text, the record of its four early passes and the objects before and after the
    split. -/
def load (n : String) : IO (String × Pre.Rec × H.Object × H.Object) := loadFile (path n)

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
    let (_, pre, h, h') ← load n
    let (ci, cr) := ((changed h.init h'.init).length, (changed h.runtime h'.runtime).length)
    unless ci == i && cr == r do fail s!"{n}: {ci} changed init and {cr} runtime functions"
    accepts n h h'
    -- no step before the split: the early check accepts, and the object before `fold_fresh` is `h`
    unless Pre.check pre h do fail s!"{n}: Pre.check rejects: {repr (Pre.why pre h)}"
    unless (Pre.why pre h).isNone do
      fail s!"{n}: Pre.check accepts, but `Pre.why` gives {repr (Pre.why pre h)}"
    unless pre.isEmpty do fail s!"{n}: the record of the early passes has a step"
    unless decide (pre.before h = h) do fail s!"{n}: the object before fold_fresh is not the one before the split"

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
  let (_, _, h, h') ← load n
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

/-- The sidecar `j` with the key `key` of the lowering of section `sec` edited by `f`. -/
def editLowering (sec key : String) (f : Json → Json) : Json → Json :=
  modObj "sections" fun
    | .arr ss => .arr (ss.map fun s =>
        if s.getObjValAs? String "name" == .ok sec then modObj "lowering" (modObj key f) s else s)
    | j => j

/-- The text of the first snapshot of the record's `lowered`, edited by `f`. -/
def editLowered (f : String → String) : Json → Json := modObj "lowered" (modIdx 0 (modObj "text" (modStr f)))

/-- The record with its pass `i` edited by `f`. -/
def editPass (i : Nat) (f : Json → Json) : Json → Json := modObj "passes" (modIdx i f)

/-- The record with the text of the first function the step of pass `i` lists edited by `f`. -/
def editOut (i : Nat) (f : String → String) : Json → Json :=
  editPass i (modObj "steps" (modIdx 0 (modObj "funcs"
    (modIdx 0 (modObj "out" (modObj "text" (modStr f)))))))

/-- The text of the first function of the edge split's step (pass 8), edited by `f`. -/
def editChanged (f : String → String) : Json → Json := editOut 8 f

/-- The record with the snapshot of the first function of step `j` of pass `i` edited by `f`. -/
def editStepSnap (i j : Nat) (f : Json → Json) : Json → Json :=
  editPass i (modObj "steps" (modIdx j (modObj "funcs" (modIdx 0 (modObj "out" f)))))

/-- The record with the text of the first function of step `j` of pass `i` edited by `f`. -/
def editStep (i j : Nat) (f : String → String) : Json → Json :=
  editStepSnap i j (modObj "text" (modStr f))

/-- The record with the text of the function `n`, in each function step of step `j` of pass `i` that
    lists it, edited by `f`. -/
def editOutOf (i j : Nat) (n : String) (f : String → String) : Json → Json :=
  editPass i (modObj "steps" (modIdx j (modObj "funcs" fun
    | .arr xs => .arr (xs.map fun e =>
        if (e.getObjValD "out").getObjValAs? String "func" == .ok n then
          modObj "out" (modObj "text" (modStr f)) e else e)
    | j => j)))

/-- The `lowered` snapshot of the function `n` of a record. -/
def loweredSnap (rec : Json) (n : String) : Json :=
  (((rec.getObjValD "lowered").getArr?.toOption.getD #[]).find?
    (·.getObjValAs? String "func" == .ok n)).getD .null

/-- The snapshots of the function `n` that the first four passes of a record list, in order. -/
def memOuts (rec : Json) (n : String) : List Json :=
  (((rec.getObjValD "passes").getArr?.toOption.getD #[]).toList.take 4).flatMap fun p =>
    ((p.getObjValD "steps").getArr?.toOption.getD #[]).toList.flatMap fun st =>
      (((st.getObjValD "funcs").getArr?.toOption.getD #[]).toList.map (·.getObjValD "out")).filter
        (·.getObjValAs? String "func" == .ok n)

/-- The snapshot of the function `n` just before `fold_fresh`: the last the first four passes list,
    else its `lowered` one. -/
def foldSnap (rec : Json) (n : String) : Json := (memOuts rec n).getLast?.getD (loweredSnap rec n)

/-- The facts of a step without any. -/
def noFacts : Json :=
  Json.mkObj [("known_bits", .arr #[]), ("demanded_bits", .null), ("sccp", .null),
    ("finite_loops", .arr #[]), ("gvn", .null), ("ranges", .null)]

/-- A step of the pass `kind` that lists the snapshots `outs`. -/
def stepOf (kind : String) (outs : List Json) : Json :=
  Json.mkObj [("kind", .str kind), ("funcs", .arr (outs.map fun o =>
    Json.mkObj [("out", o), ("facts", noFacts)]).toArray)]

/-- The list `l` with its element `i` edited by `f`. -/
def modAt {α : Type} (i : Nat) (f : α → α) (l : List α) : List α :=
  l.mapIdx fun j x => if j == i then f x else x

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  -- version 9 only (the reader's own check: the sidecar readers reject 8 too, below), and the record
  -- must be there
  for v in [4, 5, 6, 7, 8] do
    errorsWith s!"version {v}" s!"sidecar version {v}: no record"
      (objectsOf (text.replace "\"version\": 9" s!"\"version\": {v}"))
  errors "no record" (objectsOf (text.replace "\"pre_machine_steps\"" "\"pre_machine_steps_\""))
  let .ok (pre, S') := preOf text "runtime" | fail "FeConstant: no record"
  unless pre.beforeFold.length == 52 && pre.changed.map (·.length) == [0, 0, 0, 0, 5] do
    fail s!"FeConstant runtime: {pre.beforeFold.length} before fold_fresh, {pre.changed.map (·.length)} changed"
  unless (pre.before S').isOk do fail "FeConstant runtime: the record does not fit the section"
  errorsWith "a record of four passes" "the record has 4 passes, not 5"
    ({ pre with changed := pre.changed.drop 1 }.before S')
  -- a record that is not of the section
  let c := pre.changed[4]!.head!
  errorsWith "an output that is not the section's function" "the last to change it"
    (pre.before (replaceFunc S' c.name { c with rets := .unit :: c.rets }))
  let noLowered : PreSteps := { pre with beforeFold := pre.beforeFold.filter (·.name != c.name) }
  errorsWith "a changed function with no lowered text" "with no `lowered` text" (noLowered.before S')
  let lacking : PreSteps :=
    { pre with beforeFold := pre.beforeFold.drop 1
               changed := pre.changed.map (·.filter fun f => f.name != pre.beforeFold[0]!.name) }
  errorsWith "a function of the section the record lacks" "not in the record's `lowered`"
    (lacking.before S')
  let u := (pre.beforeFold.filter fun f => !pre.changed.any (·.any (·.name == f.name))).head!
  let differs : PreSteps := { pre with beforeFold := pre.beforeFold.map fun f =>
    if f.name == u.name then { f with rets := .unit :: f.rets } else f }
  errorsWith "an unchanged function that differs" s!"{u.name}: an unchanged function differs"
    (differs.before S')
  -- the section before the split is the record's lowered functions, and each pass's functions are
  -- as they stood
  let .ok (ins, S) := pre.before S' | fail "unreachable"
  unless S.module.funcs.length == pre.beforeFold.length && S.module.funcs.all pre.beforeFold.contains do
    fail "the section before the split is not the record's functions before fold_fresh"
  unless ins.map (·.length) == [0, 0, 0, 0, 5] do fail "the functions each pass changed"
  -- a section with two functions of one name
  errorsWith "two functions of one name in source_ir" "a function twice"
    (pre.before { S' with module := { S'.module with funcs := S'.module.funcs ++ S'.module.funcs.take 1 } })
  -- a function two passes changed: the version between them is the later pass's input, and nothing
  -- else is asked of it, so the record is read; the last pass's output is the section's
  let fl := (pre.beforeFold.find? (·.name == c.name)).get!
  let x : HFunc := { fl with rets := .unit :: fl.rets }
  let two : PreSteps := { pre with changed := modAt 1 (· ++ [x]) pre.changed }
  let .ok (ins₂, S₂) := two.before S' | fail "a function two passes changed: not read"
  unless ins₂.map (·.length) == [0, 1, 0, 0, 5] && ins₂[1]! == [fl] && ins₂[4]!.head? == some x &&
      S₂.module.func? c.name == some x && ins₂[4]!.tail == ins[4]!.tail do
    fail "a function two passes changed: the versions before each pass"
  let swap (l : List HFunc) : List HFunc := l.map fun g => if g.name == c.name then x else g
  let lastWrong : PreSteps := { pre with changed := modAt 4 swap (modAt 1 (· ++ [c]) pre.changed) }
  errorsWith "the last pass to change a function leaves another version" "the last to change it"
    (lastWrong.before S')

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let read (f : Json → Json) := objectsOf (editRecord "runtime" f json).compress
  let passes (f : Array Json → Array Json) : Json → Json :=
    modObj "passes" fun | .arr ps => .arr (f ps) | j => j
  unless (read id).isOk do fail "FeConstant: the unedited record is not read"
  let record0 := ((json.getObjValD "sections").getArrVal? 1 |>.toOption.getD .null).getObjValD "lowering"
    |>.getObjValD "pre_machine_steps"
  -- not nine passes (the five of version 8 among them)
  errorsWith "eight passes" "8 passes, not 9" (read (passes (·.pop)))
  errorsWith "ten passes" "10 passes, not 9" (read (passes fun ps => ps ++ ps.extract 0 1))
  errorsWith "no pass" "0 passes, not 9" (read (passes fun _ => #[]))
  errorsWith "the five passes of version 8" "5 passes, not 9" (read (passes (·.extract 4 9)))
  errorsWith "the four memory passes only" "4 passes, not 9" (read (passes (·.extract 0 4)))
  -- nine, not in the order of the compiler's
  errorsWith "the first two passes exchanged" "the pass mem_legalize stands where legalize_edge_split belongs"
    (read (passes fun ps => #[ps[1]!, ps[0]!] ++ ps.extract 2 9))
  errorsWith "mem_cleanup and raw_memory_cleanup exchanged"
    "the pass raw_memory_cleanup stands where mem_cleanup belongs"
    (read (passes fun ps => ps.extract 0 2 ++ #[ps[3]!, ps[2]!] ++ ps.extract 4 9))
  errorsWith "fold_fresh first" "the pass fold_fresh stands where legalize_edge_split belongs"
    (read (passes fun ps => #[ps[4]!] ++ ps.extract 0 4 ++ ps.extract 5 9))
  errorsWith "the last five passes exchanged in pairs"
    "the pass keccak_words stands where fold_fresh belongs"
    (read (passes fun ps => ps.extract 0 4 ++ #[ps[5]!, ps[4]!] ++ ps.extract 6 9))
  errorsWith "the edge split first" "the pass edge_split stands where legalize_edge_split belongs"
    (read (passes fun ps => #[ps[8]!] ++ ps.extract 0 8))
  errorsWith "the edge split before fold_fresh" "the pass edge_split stands where fold_fresh belongs"
    (read (passes fun ps => ps.extract 0 4 ++ #[ps[8]!] ++ ps.extract 4 8))
  errorsWith "a pass twice" "the pass fold_fresh stands where keccak_words belongs"
    (read (passes fun ps => ps.extract 0 5 ++ #[ps[4]!] ++ ps.extract 6 9))
  errorsWith "a memory pass twice" "the pass legalize_edge_split stands where mem_legalize belongs"
    (read (passes fun ps => #[ps[0]!, ps[0]!] ++ ps.extract 2 9))
  -- a kind that is none of the nine, and a machine pass's
  errorsWith "an unknown kind" "the pass bogus stands where fold_fresh belongs"
    (read (editPass 4 (modObj "kind" fun _ => .str "bogus")))
  errorsWith "an unknown kind in the first pass" "the pass bogus stands where legalize_edge_split belongs"
    (read (editPass 0 (modObj "kind" fun _ => .str "bogus")))
  for k in ["cfg_cleanup", "scalar_canonicalize", "coalesce_copies"] do
    errorsWith s!"the machine pass {k}" s!"the pass {k} stands where promote_mallocs belongs"
      (read (editPass 6 (modObj "kind" fun _ => .str k)))
    errorsWith s!"the machine pass {k} among the memory passes"
      s!"the pass {k} stands where mem_legalize belongs" (read (editPass 1 (modObj "kind" fun _ => .str k)))
  -- a step of another kind than its pass, a machine pass's too
  for k in ["keccak_words", "fold_fresh", "cfg_cleanup", "bogus"] do
    errorsWith s!"the step {k} in the edge split" s!"the step of the pass edge_split is {k}"
      (read (editPass 8 (modObj "steps" (modIdx 0 (modObj "kind" fun _ => .str k)))))
  -- `mem_cleanup`'s steps are `dead_slots` and `mem_adce`: none of another kind, not the pass's
  -- own, and these two only there
  for k in ["mem_cleanup", "mem_legalize", "keccak_words", "raw_memory_cleanup", "edge_split",
      "cfg_cleanup", "bogus"] do
    for j in [0, 1] do
      errorsWith s!"step {j} of mem_cleanup is {k}" s!"the step of the pass mem_cleanup is {k}"
        (read (editPass 2 (modObj "steps" (modIdx j (modObj "kind" fun _ => .str k)))))
  for k in ["dead_slots", "mem_adce"] do
    for (i, kind) in [(0, "legalize_edge_split"), (1, "mem_legalize"), (3, "raw_memory_cleanup"),
        (4, "fold_fresh"), (5, "keccak_words"), (8, "edge_split")] do
      errorsWith s!"a {k} step in {kind}" s!"the step of the pass {kind} is {k}"
        (read (editPass i (modObj "steps" fun _ => .arr
          #[stepOf k [(record0.getObjValD "lowered").getArrVal? 0 |>.toOption.getD .null]])))
  -- two steps in a pass (a pass with a step, and one with none), but in `mem_cleanup`
  errorsWith "two steps in the edge split" "the pass edge_split has more than one step"
    (read (editPass 8 (modObj "steps" dupFirst)))
  errorsWith "two steps in mem_legalize" "the pass mem_legalize has more than one step"
    (read (editPass 1 (modObj "steps" dupFirst)))
  let step := record0.getObjValD "passes" |>.getArrVal? 8 |>.toOption.getD .null
    |>.getObjValD "steps" |>.getArrVal? 0 |>.toOption.getD .null
  errorsWith "two steps in fold_fresh" "the pass fold_fresh has more than one step"
    (read (editPass 4 (modObj "steps" fun _ => .arr #[step, step])))
  errorsWith "two steps in legalize_edge_split" "the pass legalize_edge_split has more than one step"
    (read (editPass 0 (modObj "steps" fun _ => .arr #[step, step])))
  errorsWith "two steps in raw_memory_cleanup" "the pass raw_memory_cleanup has more than one step"
    (read (editPass 3 (modObj "steps" fun _ => .arr #[step, step])))
  -- `mem_cleanup` has any number of steps: its last again, or only its `mem_adce`, are read
  unless (read (editPass 2 (modObj "steps" fun | .arr ss => .arr (ss ++ ss.extract 1 2) | j => j))).isOk do
    fail "a mem_cleanup step twice: not read"
  unless (read (editPass 2 (modObj "steps" fun | .arr ss => .arr (ss.extract 1 2) | j => j))).isOk do
    fail "mem_cleanup with its mem_adce only: not read"
  -- but no step of it lists no function
  for j in [0, 1] do
    errorsWith s!"an empty step {j} of mem_cleanup" "a step of the pass mem_cleanup lists no function"
      (read (editPass 2 (modObj "steps" (modIdx j (modObj "funcs" fun _ => .arr #[])))))
  -- an empty step of another pass reads as no step (the compiler writes none)
  unless (read (editPass 4 (modObj "steps" fun _ => .arr #[stepOf "fold_fresh" []]))).isOk do
    fail "an empty step of fold_fresh: not read"
  -- `func_behavior` is null
  for (i, k) in [(0, "legalize_edge_split"), (1, "mem_legalize"), (2, "mem_cleanup"),
      (3, "raw_memory_cleanup"), (4, "fold_fresh"), (8, "edge_split")] do
    for v in [Json.arr #[], .str "x", .num 0, .bool false] do
      errorsWith s!"func_behavior {v.compress} in {k}" s!"the pass {k} has func_behavior"
        (read (editPass i (modObj "func_behavior" fun _ => v)))
  -- no facts
  errorsWith "facts in the edge split's function step" "a function step of edge_split has facts"
    (read (editPass 8 (modObj "steps" (modIdx 0 (modObj "funcs" (modIdx 0 (modObj "facts"
      (modObj "known_bits" fun _ => .arr #[.arr #[.num 1, .num 0, .num 0]]))))))))
  for (i, k) in [(1, "mem_legalize"), (2, "mem_cleanup")] do
    errorsWith s!"facts in {k}'s function step" s!"a function step of {k} has facts"
      (read (editPass i (modObj "steps" (modIdx 0 (modObj "funcs" (modIdx 0 (modObj "facts"
        (modObj "known_bits" fun _ => .arr #[.arr #[.num 1, .num 0, .num 0]])))))))) 
  -- `raw_memory_cleanup` runs at `-O1` and `-Os` only, so it has no step at the profile `off`, which
  -- FeConstant has; at the others the step, here a function as it was, is read
  let rawStep := stepOf "raw_memory_cleanup" [loweredSnap record0 "contract_runtime_root_FeConstant"]
  errorsWith "a raw_memory_cleanup step at the profile off" "the pass raw_memory_cleanup has a step at the profile off"
    (read (editPass 3 (modObj "steps" fun _ => .arr #[rawStep])))
  for p in ["speed", "size"] do
    unless (read fun j => modObj "profile" (fun _ => .str p)
        (editPass 3 (modObj "steps" fun _ => .arr #[rawStep]) j)).isOk do
      fail s!"a raw_memory_cleanup step at the profile {p}: not read"
  -- the record is of the section: the output of the last pass that changed a function is the
  -- section's function, and an unlisted function's `lowered` text is
  errorsWith "an output that is not the section's function" "the last to change it"
    (read (editOut 8 (·.replace "lt v1 4.i256" "lt v1 5.i256")))
  errorsWith "an unlisted function whose lowered text differs"
    "contract_recv_abi_FeConstant_2243657065: an unchanged function differs from the section's"
    (read (modObj "lowered" (modIdx 1 (modObj "text" (modStr (·.replace "eq v1 0.i256" "eq v1 1.i256"))))))
  errorsWith "a function of the section missing from lowered" "not in the record's `lowered`"
    (read (modObj "lowered" fun | .arr xs => .arr (xs.extract 0 1 ++ xs.extract 2 xs.size) | j => j))
  -- a function that a pass of the memory legalization lists has a `lowered` snapshot
  errorsWith "a function of mem_legalize missing from lowered"
    "input: a function of the pass mem_legalize with no `lowered` text"
    (read (modObj "lowered" fun | .arr xs => .arr (xs.filter (·.getObjValAs? String "func" != .ok "input")) | j => j))
  -- a snapshot the handover reader cannot read: the error says which pass and function.  For a
  -- function the passes of the memory legalization do not list it is its `lowered` text
  errorsWith "an unreadable snapshot of lowered" "lowered, function contract_runtime_root_FeConstant: "
    (read (editLowered (· ++ "x")))
  errorsWith "an unreadable snapshot of the edge split" "pass edge_split, function contract_runtime_root_FeConstant: "
    (read (editOut 8 (· ++ "x")))
  -- a function that two passes changed.  `keccak_words` lists the split's function with its `lowered`
  -- text, so the record is as before in the passes that count: read, and `S13.check` accepts the
  -- split as it did; `Pre.check` accepts the pass (the function is as it was, so `S11a` has an
  -- equal pair) when the text is the `lowered` one, and refuses it when it is another
  let record := ((json.getObjValD "sections").getArrVal? 1 |>.toOption.getD .null).getObjValD "lowering"
    |>.getObjValD "pre_machine_steps"
  let fname := "contract_runtime_root_FeConstant"
  let low := loweredSnap record fname
  let withKeccak (out : Json) :=
    read (editPass 5 (modObj "steps" fun _ => .arr #[stepOf "keccak_words" [out]]))
  let .ok (r, h, h') := withKeccak low | fail "a function two passes changed: not read"
  unless r.keccakWords.runtime.map (·.name) == [fname] && r.keccakWords.init.isEmpty &&
      r.foldFresh.isEmpty && r.promoteMallocs.isEmpty && r.unitErasure.isEmpty do
    fail "a function two passes changed: the record of the early passes"
  unless Pre.check r h && (Pre.why r h).isNone do fail "a function two passes changed: Pre.check"
  accepts "a function two passes changed, the first leaving its text" h h'
  -- the first pass leaves another text: that is the split's input, which the split's check refuses
  let lowX := modObj "text" (modStr (·.replace "lt v1 4.i256" "lt v1 5.i256")) low
  let .ok (r₂, h₂, h'₂) := withKeccak lowX | fail "a function two passes changed: not read"
  unless h'₂.runtime.module.func? fname == h'.runtime.module.func? fname &&
      h₂.runtime.module.func? fname != h.runtime.module.func? fname do
    fail "a function two passes changed: the object before the split"
  rejects "a function two passes changed, the first leaving another text" "statements differ" h₂ h'₂
  unless !Pre.check r₂ h₂ && Pre.why r₂ h₂ == some ("keccak_words", "runtime", s!"{fname}: statements differ") do
    fail s!"a function two passes changed, the first leaving another text: Pre.why {repr (Pre.why r₂ h₂)}"
  -- the split's own output must be the section's
  let edgeOut := ((record.getObjValD "passes").getArrVal? 8 |>.toOption.getD .null).getObjValD "steps"
    |>.getArrVal? 0 |>.toOption.getD .null |>.getObjValD "funcs" |>.getArrVal? 0 |>.toOption.getD .null
    |>.getObjValD "out"
  errorsWith "the last pass leaves another text than the first" "the last to change it"
    (read fun j => editOut 8 (·.replace "lt v1 4.i256" "lt v1 5.i256")
      (editPass 5 (modObj "steps" fun _ => .arr #[stepOf "keccak_words" [edgeOut]]) j))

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
  let read (f : Json → Json) : Except String (Pre.Rec × H.Object × H.Object) :=
    objectsOf (editRecord "runtime" f json).compress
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
    (read (editPass 8 (modObj "steps" (modIdx 0 (modObj "funcs" dupFirst)))))
  -- a section twice in the sidecar
  errorsWith "a section twice" "a section twice"
    (objectsOf (modObj "sections" dupFirst json).compress)

/-- The record's `lowered` snapshot of the function `n`, its text edited by `f`. -/
def editLoweredOf (n : String) (f : String → String) : Json → Json :=
  modObj "lowered" fun
    | .arr xs => .arr (xs.map fun e =>
        if e.getObjValAs? String "func" == .ok n then modObj "text" (modStr f) e else e)
    | j => j

/-! ## A real `keccak_words` step: WETH9

WETH9 at `-O0` has one in each section (the function `keccak_words`, which `evm_keccak256_words`
becomes `alloca`, `mstore`s and `evm_keccak256`).  The reader reads it; the split is checked as
before; the early check accepts the pass (S11a) and refuses its mutants, giving the reason. -/

#eval show IO Unit from do
  let (text, r, h, h') ← loadFile wethPath
  accepts "WETH9" h h'
  unless r.keccakWords.init.map (·.name) == ["keccak_words"] &&
      r.keccakWords.runtime.map (·.name) == ["keccak_words"] do
    fail "WETH9: the functions keccak_words changed"
  unless r.foldFresh.isEmpty && r.promoteMallocs.isEmpty && r.unitErasure.isEmpty do
    fail "WETH9: another early pass has a step"
  -- every pass's check accepts, `keccak_words`' by S11a (the pass has a step), so `Pre.check`
  -- does; each check gets the object after its pass
  let h₃ := r.unitErasure.before h
  let h₂ := r.promoteMallocs.before h₃
  let h₁ := r.keccakWords.before h₂
  unless Pre.checkFoldFresh h₁ r.foldFresh && Pre.checkKeccakWords h₂ r.keccakWords &&
      Pre.checkPromoteMallocs h₃ r.promoteMallocs && Pre.checkUnitErasure h r.unitErasure do
    fail "WETH9: the checks of the passes"
  unless !r.keccakWords.isEmpty && S11a.check h₁ h₂ do fail "WETH9: S11a.check"
  unless S11a.checkUpdate h₂ r.keccakWords.init r.keccakWords.runtime do fail "WETH9: S11a.checkUpdate"
  unless Pre.check r h do fail s!"WETH9: Pre.check rejects: {repr (Pre.why r h)}"
  unless (Pre.why r h).isNone do
    fail s!"WETH9: Pre.check accepts, but Pre.why gives {repr (Pre.why r h)}"
  -- the object before `fold_fresh` has the function as it was, with `evm_keccak256_words`; the
  -- object before the split has it as the pass left it, without
  let h₀ := r.before h
  let f₀ := (h₀.runtime.module.func? "keccak_words").get!
  let f₁ := (h.runtime.module.func? "keccak_words").get!
  unless f₀ != f₁ && h₀.runtime.module.funcs.length == h.runtime.module.funcs.length do
    fail "WETH9: the object before fold_fresh"
  let has (f : HFunc) (name : String) : Bool :=
    f.blocks.any fun b => b.body.any fun s => ((repr s.inst).pretty.splitOn name).length > 1
  unless has f₀ "keccakWords" && !has f₁ "keccakWords" do
    fail "WETH9: the keccak_words function before and after the pass"
  -- a snapshot of the step that cannot be read: the error names the pass and the function
  let .ok json := Json.parse text | fail "WETH9: not JSON"
  let source := ((json.getObjValD "sections").getArrVal? 1 |>.toOption.getD .null).getObjValD "lowering"
  let types := ((source.getObjValAs? String "source_ir").toOption.getD "").splitOn "\n"
    |>.filter (·.startsWith "type ")
  for (what, decl) in otherDecls types do
    errorsWith s!"WETH9 keccak_words step output: {what}" "pass keccak_words, function keccak_words: "
      (objectsOf (editRecord "runtime" (editOut 5 (decl ++ ·)) json).compress)
    errorsWith s!"WETH9 keccak_words step output: {what} after the function" "declares functions only"
      (objectsOf (editRecord "runtime" (editOut 5 (· ++ decl)) json).compress)
  errorsWith "WETH9: an unreadable keccak_words output" "pass keccak_words, function keccak_words: "
    (objectsOf (editRecord "runtime" (editOut 5 (· ++ "x")) json).compress)
  errorsWith "WETH9: an unreadable keccak_words output (init)" "pass keccak_words, function keccak_words: "
    (objectsOf (editRecord "init" (editOut 5 (· ++ "x")) json).compress)
  -- mutants of the recorded step, in each section, that the reader still reads: the input's word
  -- changed (the `lowered` text of the function), and the output changed with the section's
  -- function (`source_ir`), which the reader requires to be the last listing's output.  `S13.check`
  -- accepts the split as before, `Pre.check` refuses the step and `Pre.why` gives S11a's reason
  let hashIn := "evm_keccak256_words v11"
  let loadOld := "v11.i256 = mload v10 i256;"
  let storeOut := "mstore v14 v11 i256;"
  let lenOut := "evm_keccak256 v14 32.i256"
  let allocOut := "v13.*[i256; 1] = alloca [i256; 1];"
  for sec in ["init", "runtime"] do
    let secText := ((json.getObjValD "sections").getArr?.toOption.getD #[]).find?
      (·.getObjValAs? String "name" == .ok sec) |>.getD .null
    let lowering := secText.getObjValD "lowering"
    let src := lowering.getObjValAs? String "source_ir" |>.toOption.getD ""
    let record := lowering.getObjValD "pre_machine_steps"
    let inFn := (foldSnap record "keccak_words").getObjValAs? String "text" |>.toOption.getD ""
    let outFn := ((((record.getObjValD "passes").getArrVal? 5 |>.toOption.getD .null).getObjValD "steps"
      |>.getArrVal? 0 |>.toOption.getD .null).getObjValD "funcs" |>.getArrVal? 0 |>.toOption.getD .null
      |>.getObjValD "out").getObjValAs? String "text" |>.toOption.getD ""
    unless (src.splitOn outFn).length == 2 && (inFn.splitOn hashIn).length == 2 &&
        (inFn.splitOn loadOld).length == 2 && (outFn.splitOn storeOut).length == 2 &&
        (outFn.splitOn lenOut).length == 2 && (outFn.splitOn allocOut).length == 2 do
      fail s!"WETH9 {sec}: the function keccak_words is not as the mutants expect"
    -- the input's function edited, and the output's with the section's function alike
    let inMut (f : String → String) : Json := editRecord sec (editOutOf 2 1 "keccak_words" f) json
    let outMut (f : String → String) : Json :=
      editLowering sec "source_ir" (modStr (·.replace outFn (f outFn))) (editRecord sec (editOut 5 f) json)
    for (what, j', sub) in [
        ("the input's word is another", inMut (·.replace hashIn "evm_keccak256_words v5"), "window differs"),
        ("the input has another load", inMut (·.replace loadOld "v11.i256 = mload v9 i256;"), "statements differ"),
        ("the output stores another word", outMut (·.replace storeOut "mstore v14 v5 i256;"), "window differs"),
        ("the output hashes another length", outMut (·.replace lenOut "evm_keccak256 v14 64.i256"), "window differs"),
        ("the output's scratch block is another type",
          outMut (·.replace allocOut "v13.*[i256; 2] = alloca [i256; 2];"), "window differs"),
        ("the output names the digest as the input's result", outMut (·.replace "v15" "v4"), "a new id is in the input"),
        ("the output names the digest as an input id", outMut (·.replace "v15" "v7"), "a new id is in the input"),
        ("the output names the digest as its own scratch id", outMut (·.replace "v15" "v14"), "a new id is defined twice")] do
      let .ok (r', h₀, h₀') := objectsOf j'.compress | fail s!"WETH9 {sec}: {what}: not read"
      accepts s!"WETH9 {sec}: {what}: the split" h₀ h₀'
      let h₂' := r'.promoteMallocs.before (r'.unitErasure.before h₀)
      if Pre.check r' h₀ || Pre.checkKeccakWords h₂' r'.keccakWords ||
          S11a.check (r'.keccakWords.before h₂') h₂' then
        fail s!"WETH9 {sec}: {what}: accepted"
      match Pre.why r' h₀ with
      | some ("keccak_words", s, d) =>
        unless s == sec && d == s!"keccak_words: {sub}" do
          fail s!"WETH9 {sec}: {what}: rejected as {repr (Pre.why r' h₀)}, not `{sub}`"
      | w => fail s!"WETH9 {sec}: {what}: Pre.why gives {repr w}"
  -- a step that lists a function the object after the pass lacks is refused, and says so
  let ghost : Pre.Changed := { r.keccakWords with
    runtime := ⟨"ghost", f₁.params, f₁.rets, f₁.blocks⟩ :: r.keccakWords.runtime }
  if Pre.checkKeccakWords h₂ ghost then fail "WETH9: a step that lists a function the object lacks: accepted"
  unless Pre.whyKeccakWords h₂ ghost ==
      some ("runtime", "ghost: not in the object after the pass") do
    fail s!"WETH9: a step that lists a function the object lacks: {repr (Pre.whyKeccakWords h₂ ghost)}"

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
  -- version 8 (five passes before the split) is not read by either reader, nor are 6, 7 and 10
  for v in [6, 7, 8, 10] do
    errorsWith s!"version {v}" s!"sidecar version {v}, not one of [4, 5, 9]"
      (obj (json.setObjVal! "version" (toJson v)))
    errorsWith s!"version {v} (machine IR's reader)" s!"sidecar version {v}, not one of [4, 5, 9]"
      (side (json.setObjVal! "version" (toJson v)))
  -- the placement record is read from version 9 only: both sections of this file's version 9 read,
  -- and no other version does, version 8 (the one before) among them
  for sec in ["init", "runtime"] do
    unless (placementOf text sec).isOk do fail s!"FeConstant: the placement record of {sec}"
    for v in [4, 5, 6, 7, 8, 10] do
      errorsWith s!"placementOf, version {v}, {sec}" s!"sidecar version {v} has no placement record"
        (placementOf (json.setObjVal! "version" (toJson v)).compress sec)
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

/-! ## The first four passes: shape only, texts kept

A snapshot of `lowered` or of a step of the four passes of the memory legalization is checked for its
JSON shape and kept as strings (`PreSteps.mem`): its text has aggregate instructions, which the
handover reader reads since H has aggregates, but nothing here needs.  What is read is each function's text just before `fold_fresh`, the
last that the four passes list, else its `lowered` text. -/

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let read (f : Json → Json) := objectsOf (editRecord "runtime" f json).compress
  let record := ((json.getObjValD "sections").getArrVal? 1 |>.toOption.getD .null).getObjValD "lowering"
    |>.getObjValD "pre_machine_steps"
  let .ok (pre, _) := preOf text "runtime" | fail "FeConstant: no record"
  -- the record keeps the names, texts and instruction ids as strings, in order
  let snapsOf (j : Json) : List (String × String × List (List Nat)) :=
    (j.getArr?.toOption.getD #[]).toList.map fun s =>
      (s.getObjValAs? String "func" |>.toOption.getD "", s.getObjValAs? String "text" |>.toOption.getD "",
        s.getObjValAs? (List (List Nat)) "insts" |>.toOption.getD [])
  let stepsOf (i : Nat) : List (String × List (String × String × List (List Nat))) :=
    ((((record.getObjValD "passes").getArrVal? i).toOption.getD .null).getObjValD "steps"
      |>.getArr?.toOption.getD #[]).toList.map fun st =>
      (st.getObjValAs? String "kind" |>.toOption.getD "",
        snapsOf (.arr ((st.getObjValD "funcs").getArr?.toOption.getD #[] |>.map (·.getObjValD "out"))))
  let keptOf (i : Nat) := (pre.mem.passes.getD i []).map fun (k, fs) =>
    (k, fs.map fun s => (s.name, s.text, s.insts))
  unless pre.mem.lowered.map (fun s => (s.name, s.text, s.insts)) == snapsOf (record.getObjValD "lowered") &&
      pre.mem.lowered.length == 52 do
    fail "FeConstant runtime: the kept `lowered` snapshots"
  unless pre.mem.passes.length == 4 && [0, 1, 2, 3].all fun i => keptOf i == stepsOf i do
    fail "FeConstant runtime: the kept steps of the first four passes"
  unless pre.mem.passes.map (·.map fun (k, fs) => (k, fs.length)) ==
      [[], [("mem_legalize", 17)], [("dead_slots", 1), ("mem_adce", 17)], []] do
    fail s!"FeConstant runtime: the steps of the first four passes: {pre.mem.passes.map (·.map (·.1))}"
  -- each function's text before `fold_fresh` is the one of its last listing (else of `lowered`)
  for s in pre.mem.lowered do
    let .ok snap := parseRawSnap "t" (foldSnap record s.name) | fail s!"{s.name}: not a snapshot"
    match snap.read "t" with
    | .ok f => unless pre.beforeFold.find? (·.name == s.name) == some f do fail s!"{s.name}: the text before fold_fresh"
    | .error e => fail s!"{s.name}: the text before fold_fresh: {e}"
  unless pre.beforeFold.map (·.name) == pre.mem.lowered.map (·.name) do fail "the functions before fold_fresh"
  -- an instruction the handover reader does not read, in a text that is not the one before
  -- `fold_fresh`: read, whatever the text is
  let agg (t : String) : String :=
    t.replace "block0:\n" "block0:\n        v9999.i256 = frobnicate 1.i256;\n"
  for (what, e) in [("an unreadable instruction in the first output of mem_legalize", editStep 1 0 agg),
      ("no function in it", editStep 1 0 fun _ => ""),
      ("a declaration before it", editStep 1 0 ("target = \"evm-ethereum-osaka\"\n" ++ ·)),
      ("an unreadable instruction in the first output of dead_slots", editStep 2 0 agg),
      ("an unreadable instruction in the lowered text of a function mem_legalize lists", editLoweredOf "input" agg),
      ("an unreadable lowered text of a function mem_legalize lists", editLoweredOf "input" (· ++ "x")),
      ("ids that do not match in the first output of mem_legalize",
        editStepSnap 1 0 (modObj "insts" fun _ => .arr #[]))] do
    unless (read e).isOk do fail s!"{what}: not read"
  -- the text before `fold_fresh` is read: an unreadable instruction in the last output of `mem_adce`
  -- (the first function its step lists), or in the `lowered` text of a function no pass lists;
  -- the error names the pass, the step and the function
  let adce0 := ((((record.getObjValD "passes").getArrVal? 2 |>.toOption.getD .null).getObjValD "steps"
    |>.getArrVal? 1 |>.toOption.getD .null).getObjValD "funcs" |>.getArrVal? 0 |>.toOption.getD .null)
    |>.getObjValD "out" |>.getObjValAs? String "func" |>.toOption.getD ""
  let fromAdce := s!"the text before fold_fresh, from pass mem_cleanup, step mem_adce, function {adce0}: "
  errorsWith "an unreadable instruction in the last output of mem_adce" (fromAdce ++ "unsupported instruction frobnicate")
    (read (editStep 2 1 agg))
  errorsWith "the same, an unreadable text" fromAdce (read (editStep 2 1 (· ++ "x")))
  errorsWith "ids that do not match in the last output of mem_adce"
    (fromAdce ++ s!"snapshot of {adce0}: instruction ids do not match its lines")
    (read (editStepSnap 2 1 (modObj "insts" fun _ => .arr #[])))
  errorsWith "a last output of another function" (fromAdce ++ s!"snapshot of {adce0} holds other")
    (read (editStep 2 1 (·.replace s!"%{adce0}(" "%other(")))
  errorsWith "an unreadable instruction in the lowered text of a function no pass lists"
    "the text before fold_fresh, from lowered, function contract_runtime_root_FeConstant: unsupported instruction frobnicate"
    (read (editLowered agg))
  -- (its text before `fold_fresh` is `mem_legalize`'s output, which has aggregates: it is read
  -- and is not the section's function)
  errorsWith "a legalization with no cleanup"
    "runtime: input: an unchanged function differs from the section's"
    (read (editPass 2 (modObj "steps" fun _ => .arr #[])))
  -- a function twice in a step
  for (i, k) in [(1, "mem_legalize"), (2, "mem_cleanup")] do
    errorsWith s!"a function twice in a step of {k}" s!"{k} step: a function twice"
      (read (editPass i (modObj "steps" (modIdx 0 (modObj "funcs" dupFirst)))))
  -- the shape of a snapshot of `lowered` or of a step: its keys and the types of its fields
  for (where_, edit) in [("lowered", fun (f : Json → Json) => modObj "lowered" (modIdx 0 f)),
      ("pass mem_legalize", editStepSnap 1 0), ("pass mem_cleanup", editStepSnap 2 1)] do
    errorsWith s!"{where_}: an unknown key" s!"{where_}: snapshot: unknown key extra"
      (read (edit (·.setObjVal! "extra" (.num 1))))
    for k in ["func", "func_ref", "text", "insts"] do
      errorsWith s!"{where_}: no {k}" s!"{where_}: snapshot: no key {k}" (read (edit (dropKey k)))
    errorsWith s!"{where_}: not an object" s!"{where_}: snapshot: not an object" (read (edit fun _ => .null))
    for (what, k, v, sub) in [("func a number", "func", Json.num 1, "String expected"),
        ("func_ref a string", "func_ref", .str "1", "Natural number expected"),
        ("func_ref negative", "func_ref", .num (-1), "Natural number expected"),
        ("text a number", "text", .num 1, "String expected"), ("text null", "text", .null, "String expected"),
        ("insts a number", "insts", .num 1, ""), ("insts a list of numbers", "insts", .arr #[.num 1], ""),
        ("insts with a string", "insts", .arr #[.arr #[.str "a"]], ""),
        ("insts with a negative number", "insts", .arr #[.arr #[.num (-1)]], ""),
        ("insts with a fraction", "insts", .arr #[.arr #[.num 1.5]], "")] do
      errorsWith s!"{where_}: {what}" s!"{where_}: {sub}" (read (edit (modObj k fun _ => v)))

/-! The keys of a lowering depend on the sidecar's version: 5 adds `machine_steps` to 4's, and 9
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
