import Fe.Sonatina.Stage3.Place.Read
import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why

/-!
# Tests of S13 (`s3/slice2/PLAN.md` §6 step 5)

At the interpreter: `S13.check` on the real record of FeConstant, FeScalarStore, FeERC20 and Aborter as
corpus v24 writes them at `-O0` (`S13Tests/*.O0.sidecar.json`, sidecar version 16), both
sections, accepts, and so does `Pre.check` on the record of the four passes before the split (no
step, and the object before `fold_fresh` is the one before the split); mutants made by editing the
objects the reader builds from the record (the record's `lowered` functions, or the functions of
`source_ir`) are each rejected for the reason they should be (`S13.why`, among them a pre-split
object whose fixed memory limit is not the output's); a hand-written pair with phis, and its
mutants, as text; and the reader's own checks, and what it rejects (versions 9 and 10, a record with eight
or twenty-six passes, the passes in another order, a kind that is unknown or a machine pass's, a step of
another kind than its pass (a `dead_slots` step outside `mem_cleanup`, a step of `mem_cleanup` of
another kind, a `dead_slots` or `mem_adce` step of a function after its `mem_cfg_cleanup` step), two steps (but in `mem_cleanup`), a step that lists no function (in any pass), a
step of `raw_memory_cleanup` at the profile `off`, `func_behavior`, facts, an output that is not the
section's function or a `lowered` text that differs from it, a profile the compiler does not write,
a snapshot that declares anything but its function, a snapshot of the first four passes that is not
of the right shape, a function whose text before `fold_fresh`, or before a step of the memory
legalization that lists it, the handover reader cannot read, a function or a section named twice),
and what it accepts (a function that two passes changed, texts of the first four passes that no
object needs and that the handover reader cannot read, a step of `raw_memory_cleanup` at another
profile, any number of steps in `mem_cleanup`).  The record of the memory legalization (`Mem.Rec`)
is tested against the JSON, and `Mem.check` accepts three empty steps, accepts FeConstant's,
FeScalarStore's, FeERC20's and WETH9's composite step (`MemLeg.checkUpdate`), refuses the composite
step's functions in either other step, and refuses
mutants of FeConstant's composite step.  WETH9 (`Place/Tests/WETH9.O0.sidecar.json`) has a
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

/-- The text of a sidecar file, the record of its memory legalization, the record of its four early
    passes, the object before the split and the object after it. -/
def loadFile (file : String) : IO (String × Mem.Rec × Pre.Rec × H.Object × H.Object) := do
  let text ← IO.FS.readFile file
  match objectsOf text with
  | .ok (_, _, _, m, r, h, h') => pure (text, m, r, h, h')
  | .error e => fail s!"{file}: {e}"

/-- A fixture's text, the records of its memory legalization and of its four early passes and the
    objects before and after the split. -/
def load (n : String) : IO (String × Mem.Rec × Pre.Rec × H.Object × H.Object) := loadFile (path n)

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
  for (n, i, r) in [("FeConstant", 0, 5), ("FeScalarStore", 2, 6), ("FeERC20", 5, 11),
      ("StorageOther", 0, 0), ("Aborter", 0, 4)] do
    let (_, _, pre, h, h') ← load n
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
  let (_, _, _, h, h') ← load n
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

/-- The functions of the memory legalization's steps in a section, as they were before each (the old view of the record:
    `rawMemoryCleanup` is the first pass of the raw cleanup, `cfg_cleanup`, the pass the tests edit). -/
structure MemChanged where
  legalizeEdgeSplit : List HFunc
  memLegalize : List HFunc
  memCfgCleanup : List HFunc
  rawMemoryCleanup : List HFunc

/-- The functions `legalize_edge_split`, the composite step, `mem_cfg_cleanup` and the first raw pass listed in a section. -/
def memChangedOf (p : PreSteps) : MemChanged :=
  let at' (k : Nat) := ((p.listedAt k).toOption.map (·.changed)).getD []
  ⟨at' plEdgeSplit, p.memLegalize, p.memCfgCleanup, at' plRaw⟩

/-- What the first pass of the raw cleanup (`cfg_cleanup`) listed. -/
def rawFirst (m : Mem.Rec) : Pre.Changed :=
  match m.rawMemoryCleanup.head? with
  | some (.step c) => ⟨c.steps.flatMap (·.changed.init), c.steps.flatMap (·.changed.runtime)⟩
  | _ => ⟨[], []⟩

/-- The raw cleanup's steps with `c` as what its first pass (`cfg_cleanup`) listed. -/
def rawAt (c : Pre.Changed) : List Group.Step :=
  (Group.empty Group.rawPasses).set 0 (.step ⟨[⟨"cfg_cleanup", c, {}⟩], ⟨[], []⟩, ⟨[], []⟩⟩)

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

/-- The place, in a record of version 13, of the pass `i` of the last nine of version 11: `legalize_edge_split`, `mem_legalize`
    and `mem_cleanup` are 0 to 2, `raw_memory_cleanup` is 3 (here the first pass of the raw cleanup, `cfg_cleanup`), and the five
    passes `fold_fresh` to `edge_split` are 4 to 8. -/
def latePlace (i : Nat) : Nat :=
  if i ≤ 2 then plEdgeSplit + i else if i == 3 then plRaw else plFold + (i - 4)

/-- The record with its pass `i` of the last nine (`legalize_edge_split` is 0, see `latePlace`) edited by `f`: the forty-one
    early passes come first in a record of version 13. -/
def editPass (i : Nat) (f : Json → Json) : Json → Json := modObj "passes" (modIdx (latePlace i) f)

/-- The record with its pass at place `i` edited by `f`. -/
def editEarly (i : Nat) (f : Json → Json) : Json → Json := modObj "passes" (modIdx i f)

/-- The early pass whose step lists every function of a section at `-O0` (`evm_legalize_cfg_cleanup`):
    the texts the memory legalization starts from are its outputs there. -/
def startPass : Nat := plAdce + 1

/-- Where the text the memory legalization starts from is, in an error, for a function every early pass but
    `startPass` leaves alone. -/
def startFrom : String := "pass evm_legalize_cfg_cleanup, step evm_legalize_cfg_cleanup"

/-- The record with the function `n` dropped by the last early pass (`post_validate_prune`): the function
    the section has and the record lacks. -/
def dropAtEnd (n : String) : Json → Json := fun j =>
  editEarly plPostPrune (modObj "removed" fun _ => .arr #[.str n])
    -- `mem_cleanup` lists the effects of the functions the section has then, so not of this one
    (editEarly (plEdgeSplit + 2) (modObj "func_behavior" fun
      | .arr rs => .arr (rs.filter fun r => r.getObjValAs? String "func" != .ok n)
      | x => x) j)

/-- The snapshots of the function `n` that the sixteen early passes list (steps and `added`), in order. -/
def earlyOuts (rec : Json) (n : String) : List Json :=
  ((((rec.getObjValD "passes").getArr?.toOption.getD #[]).toList.take plEdgeSplit).flatMap fun p =>
    let steps := ((p.getObjValD "steps").getArr?.toOption.getD #[]).toList.flatMap fun st =>
      ((st.getObjValD "funcs").getArr?.toOption.getD #[]).toList.map (·.getObjValD "out")
    steps ++ ((p.getObjValD "added").getArr?.toOption.getD #[]).toList).filter
    (·.getObjValAs? String "func" == .ok n)

/-- The record with the text the memory legalization starts from (the output of `startPass`) of the first
    function, edited by `f`. -/
def editLowered (f : String → String) : Json → Json :=
  editEarly startPass (modObj "steps" (modIdx 0 (modObj "funcs" (modIdx 0 (modObj "out" (modObj "text" (modStr f)))))))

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

/-- The record's snapshot of the function `n` that the memory legalization starts from (its output in
    `startPass`), edited by `f`. -/
def editLoweredSnapOf (n : String) (f : Json → Json) : Json → Json :=
  editEarly startPass (modObj "steps" (modIdx 0 (modObj "funcs" fun
    | .arr xs => .arr (xs.map fun e =>
        if (e.getObjValD "out").getObjValAs? String "func" == .ok n then modObj "out" f e else e)
    | j => j)))

/-- The record's snapshot of the function `n` that the memory legalization starts from, its text edited
    by `f`. -/
def editLoweredOf (n : String) (f : String → String) : Json → Json :=
  editLoweredSnapOf n (modObj "text" (modStr f))

/-- The record of section `sec` of the sidecar `j`, read (`parsePreSteps`). -/
def preOfJson (j : Json) (sec : String) : Except String PreSteps := do
  let sections ← j.getObjValAs? (Array Json) "sections"
  let some s := sections.find? (·.getObjValAs? String "name" == .ok sec) | throw "no section"
  parsePreSteps (← (← s.getObjVal? "lowering").getObjVal? "pre_machine_steps")

/-- The snapshot of the function `n` that the memory legalization starts from: the last the early passes
    list, else its `lowered` one. -/
def loweredSnap (rec : Json) (n : String) : Json :=
  (earlyOuts rec n).getLast?.getD ((((rec.getObjValD "lowered").getArr?.toOption.getD #[]).find?
    (·.getObjValAs? String "func" == .ok n)).getD .null)

/-- The snapshots of the function `n` that the first four passes of a record list, in order. -/
def memOuts (rec : Json) (n : String) : List Json :=
  ((((rec.getObjValD "passes").getArr?.toOption.getD #[]).toList.drop plEdgeSplit).take (plFold - plEdgeSplit)).flatMap fun p =>
    ((p.getObjValD "steps").getArr?.toOption.getD #[]).toList.flatMap fun st =>
      (((st.getObjValD "funcs").getArr?.toOption.getD #[]).toList.map (·.getObjValD "out")).filter
        (·.getObjValAs? String "func" == .ok n)

/-- The snapshot of the function `n` just before `fold_fresh`: the last the first four passes list,
    else its `lowered` one. -/
def foldSnap (rec : Json) (n : String) : Json := (memOuts rec n).getLast?.getD (loweredSnap rec n)

/-- The facts of a step without any. -/
def noFacts : Json :=
  Json.mkObj [("known_bits", .arr #[]), ("demanded_bits", .null), ("sccp", .null),
    ("finite_loops", .arr #[]), ("gvn", .null), ("ranges", .null), ("hoists", .arr #[]), ("strength", .arr #[]),
    ("load_store", .null)]

/-- A step of the pass `kind` that lists the snapshots `outs`. -/
def stepOf (kind : String) (outs : List Json) : Json :=
  Json.mkObj [("kind", .str kind), ("funcs", .arr (outs.map fun o =>
    Json.mkObj [("out", o), ("facts", noFacts)]).toArray)]

/-- The list `l` with its element `i` edited by `f`. -/
def modAt {α : Type} (i : Nat) (f : α → α) (l : List α) : List α :=
  l.mapIdx fun j x => if j == i then f x else x

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  -- version 16 only (the reader's own check: the sidecar readers reject 15 too, below), and the record
  -- must be there
  for v in [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] do
    errorsWith s!"version {v}" s!"sidecar version {v}: no record"
      (objectsOf (text.replace "\"version\": 16" s!"\"version\": {v}"))
  errors "no record" (objectsOf (text.replace "\"pre_machine_steps\"" "\"pre_machine_steps_\""))
  let .ok (pre, S') := preOf text "runtime" | fail "FeConstant: no record"
  unless pre.beforeFold.length == 53 && pre.changed.map (·.length) == [0, 0, 0, 0, 5] do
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
  -- the last thirty passes (`legalize_edge_split` first) edited as an array: the forty-one early ones stay
  let passes (f : Array Json → Array Json) : Json → Json :=
    modObj "passes" fun | .arr ps => .arr (ps.extract 0 plEdgeSplit ++ f (ps.extract plEdgeSplit passKinds.length)) | j => j
  unless (read id).isOk do fail "FeConstant: the unedited record is not read"
  let record0 := ((json.getObjValD "sections").getArrVal? 1 |>.toOption.getD .null).getObjValD "lowering"
    |>.getObjValD "pre_machine_steps"
  -- not 71 passes (the forty-one early ones and the thirty later: the three of the memory legalization, the twenty-two of the
  -- raw cleanup, the five before the split).  `r` is the place, among the thirty, of `fold_fresh`.
  let r := plFold - plEdgeSplit
  errorsWith "70 passes" "70 passes, not 71" (read (passes (·.pop)))
  errorsWith "72 passes" "72 passes, not 71" (read (passes fun ps => ps ++ ps.extract 0 1))
  errorsWith "the early passes only" "41 passes, not 71" (read (passes fun _ => #[]))
  errorsWith "the five passes of version 8" "46 passes, not 71" (read (passes (·.extract r (r + 5))))
  errorsWith "the memory passes only" "66 passes, not 71" (read (passes (·.extract 0 r)))
  errorsWith "the last thirty passes only" "30 passes, not 71"
    (read fun j => modObj "passes" (fun | .arr ps => .arr (ps.extract plEdgeSplit passKinds.length) | x => x) j)
  -- not in the order of the compiler's
  errorsWith "the first two passes exchanged" "the pass mem_legalize stands where legalize_edge_split belongs"
    (read (passes fun ps => #[ps[1]!, ps[0]!] ++ ps.extract 2 (r + 5)))
  errorsWith "mem_cleanup and the first raw pass exchanged"
    "the pass cfg_cleanup stands where mem_cleanup belongs"
    (read (passes fun ps => ps.extract 0 2 ++ #[ps[3]!, ps[2]!] ++ ps.extract 4 (r + 5)))
  errorsWith "fold_fresh first" "the pass fold_fresh stands where legalize_edge_split belongs"
    (read (passes fun ps => #[ps[r]!] ++ ps.extract 0 r ++ ps.extract (r + 1) (r + 5)))
  errorsWith "the last five passes exchanged in pairs"
    "the pass keccak_words stands where fold_fresh belongs"
    (read (passes fun ps => ps.extract 0 r ++ #[ps[r + 1]!, ps[r]!] ++ ps.extract (r + 2) (r + 5)))
  errorsWith "the edge split first" "the pass edge_split stands where legalize_edge_split belongs"
    (read (passes fun ps => #[ps[r + 4]!] ++ ps.extract 0 (r + 4)))
  errorsWith "the edge split before fold_fresh" "the pass edge_split stands where fold_fresh belongs"
    (read (passes fun ps => ps.extract 0 r ++ #[ps[r + 4]!] ++ ps.extract r (r + 4)))
  errorsWith "a pass twice" "the pass fold_fresh stands where keccak_words belongs"
    (read (passes fun ps => ps.extract 0 (r + 1) ++ #[ps[r]!] ++ ps.extract (r + 2) (r + 5)))
  errorsWith "a memory pass twice" "the pass legalize_edge_split stands where mem_legalize belongs"
    (read (passes fun ps => #[ps[0]!, ps[0]!] ++ ps.extract 2 (r + 5)))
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
  -- `mem_cleanup`'s steps are `dead_slots`, `mem_adce` and `mem_cfg_cleanup`: none of another kind, not
  -- the pass's own, and these three only there
  for k in ["mem_cleanup", "mem_legalize", "keccak_words", "raw_memory_cleanup", "edge_split",
      "cfg_cleanup", "bogus"] do
    for j in [0, 1] do
      errorsWith s!"step {j} of mem_cleanup is {k}" s!"the step of the pass mem_cleanup is {k}"
        (read (editPass 2 (modObj "steps" (modIdx j (modObj "kind" fun _ => .str k)))))
  for k in ["dead_slots", "mem_adce", "mem_cfg_cleanup"] do
    for (i, kind) in [(0, "legalize_edge_split"), (1, "mem_legalize"), (3, "cfg_cleanup"),
        (4, "fold_fresh"), (5, "keccak_words"), (8, "edge_split")] do
      errorsWith s!"a {k} step in {kind}" s!"the step of the pass {kind} is {k}"
        (read (editPass i (modObj "steps" fun _ => .arr
          #[stepOf k [(record0.getObjValD "lowered").getArrVal? 0 |>.toOption.getD .null]])))
  -- two steps in a pass (a pass with a step, and one with none), but in `mem_cleanup`
  errorsWith "two steps in the edge split" "the pass edge_split has more than one step"
    (read (editPass 8 (modObj "steps" dupFirst)))
  errorsWith "two steps in mem_legalize" "the pass mem_legalize has more than one step"
    (read (editPass 1 (modObj "steps" dupFirst)))
  let step := record0.getObjValD "passes" |>.getArrVal? (latePlace 8) |>.toOption.getD .null
    |>.getObjValD "steps" |>.getArrVal? 0 |>.toOption.getD .null
  errorsWith "two steps in fold_fresh" "the pass fold_fresh has more than one step"
    (read (editPass 4 (modObj "steps" fun _ => .arr #[step, step])))
  errorsWith "two steps in legalize_edge_split" "the pass legalize_edge_split has more than one step"
    (read (editPass 0 (modObj "steps" fun _ => .arr #[step, step])))
  errorsWith "two steps in the first raw pass" "the pass cfg_cleanup has more than one step"
    (read (editPass 3 (modObj "steps" fun _ => .arr #[step, step])))
  -- `mem_cleanup` has any number of steps: its last again, or only its `mem_adce`, are read
  unless (read (editPass 2 (modObj "steps" fun | .arr ss => .arr (ss ++ ss.extract 1 2) | j => j))).isOk do
    fail "a mem_cleanup step twice: not read"
  unless (read (editPass 2 (modObj "steps" fun | .arr ss => .arr (ss.extract 1 2) | j => j))).isOk do
    fail "mem_cleanup with its mem_adce only: not read"
  -- a `mem_cfg_cleanup` step is read (here it lists `input` with its last text: nothing to remove), and no
  -- function has a `dead_slots` or `mem_adce` step after its `mem_cfg_cleanup` step: the composite step
  -- must be the one before it, for every function
  let pushStep (k : String) (outs : List Json) : Json → Json :=
    editPass 2 (modObj "steps" fun | .arr ss => .arr (ss.push (stepOf k outs)) | j => j)
  let inputLast := foldSnap record0 "input"
  match read (pushStep "mem_cfg_cleanup" [inputLast]) with
  | .ok (_, _, _, m, _, _, _) =>
    unless m.memCfgCleanup.runtime.map (·.name) == ["input"] && m.memCfgCleanup.init.isEmpty &&
        m.memLegalize.runtime.length == 17 do fail "a mem_cfg_cleanup step: the record"
  | .error e => fail s!"a mem_cfg_cleanup step: not read: {e}"
  for k in ["dead_slots", "mem_adce"] do
    errorsWith s!"a {k} step after a mem_cfg_cleanup step" s!"input: a {k} step after a mem_cfg_cleanup step"
      (read (fun j => pushStep k [inputLast] (pushStep "mem_cfg_cleanup" [inputLast] j)))
    -- a function that has no `mem_cfg_cleanup` step yet may have one
    unless (read (fun j => pushStep k [foldSnap record0 "size"] (pushStep "mem_cfg_cleanup" [inputLast] j))).isOk do
      fail s!"a {k} step of another function after a mem_cfg_cleanup step: not read"
  -- two `mem_cfg_cleanup` steps for one function are read, the function is listed once
  match read (fun j => pushStep "mem_cfg_cleanup" [inputLast] (pushStep "mem_cfg_cleanup" [inputLast] j)) with
  | .ok (_, _, _, m, _, _, _) => unless m.memCfgCleanup.runtime.length == 1 do fail "two mem_cfg_cleanup steps: the record"
  | .error e => fail s!"two mem_cfg_cleanup steps: not read: {e}"
  errorsWith "an empty mem_cfg_cleanup step" "a step of the pass mem_cleanup lists no function"
    (read (pushStep "mem_cfg_cleanup" []))
  -- but no step of it lists no function
  for j in [0, 1] do
    errorsWith s!"an empty step {j} of mem_cleanup" "a step of the pass mem_cleanup lists no function"
      (read (editPass 2 (modObj "steps" (modIdx j (modObj "funcs" fun _ => .arr #[])))))
  -- nor does a step of any other pass (the compiler writes none)
  for (i, k) in [(0, "legalize_edge_split"), (1, "mem_legalize"), (3, "cfg_cleanup"),
      (4, "fold_fresh"), (5, "keccak_words"), (6, "promote_mallocs"), (7, "unit_erasure"), (8, "edge_split")] do
    errorsWith s!"an empty step of {k}" s!"a step of the pass {k} lists no function"
      (read (editPass i (modObj "steps" fun _ => .arr #[stepOf k []])))
  -- `func_behavior` is null for the passes that do not list it (`behaviorKinds`: `mem_cleanup` and the raw cleanup's do)
  for (i, k) in [(0, "legalize_edge_split"), (1, "mem_legalize"), (4, "fold_fresh"), (8, "edge_split")] do
    for v in [Json.arr #[], .str "x", .num 0, .bool false] do
      errorsWith s!"func_behavior {v.compress} in {k}" s!"the pass {k} has func_behavior"
        (read (editPass i (modObj "func_behavior" fun _ => v)))
  -- no facts
  errorsWith "facts in the edge split's function step" "a function step of edge_split in the pass edge_split has the fact known_bits"
    (read (editPass 8 (modObj "steps" (modIdx 0 (modObj "funcs" (modIdx 0 (modObj "facts"
      (modObj "known_bits" fun _ => .arr #[.arr #[.num 1, .num 0, .num 0]]))))))))
  for (i, k, sk) in [(1, "mem_legalize", "mem_legalize"), (2, "mem_cleanup", "dead_slots")] do
    errorsWith s!"facts in {k}'s function step" s!"a function step of {sk} in the pass {k} has the fact known_bits"
      (read (editPass i (modObj "steps" (modIdx 0 (modObj "funcs" (modIdx 0 (modObj "facts"
        (modObj "known_bits" fun _ => .arr #[.arr #[.num 1, .num 0, .num 0]])))))))) 
  -- `raw_memory_cleanup` runs at `-O1` and `-Os` only, so it has no step at the profile `off`, which
  -- FeConstant has; at the others the step, here a function as it was, is read
  let rawStep := stepOf "cfg_cleanup" [loweredSnap record0 "contract_runtime_root_FeConstant"]
  errorsWith "a raw cleanup step at the profile off" "the pass cfg_cleanup has a step at the profile off"
    (read (editPass 3 (modObj "steps" fun _ => .arr #[rawStep])))
  for p in ["speed", "size"] do
    unless (read fun j => modObj "profile" (fun _ => .str p)
        (editPass 3 (modObj "steps" fun _ => .arr #[rawStep]) j)).isOk do
      fail s!"a raw_memory_cleanup step at the profile {p}: not read"
  -- the record is of the section: the output of the last pass that changed a function is the
  -- section's function, and an unlisted function's `lowered` text is
  errorsWith "an output that is not the section's function" "the last to change it"
    (read (editOut 8 (·.replace "lt v1 4.i256" "lt v1 5.i256")))
  errorsWith "an unlisted function whose starting text differs"
    "contract_recv_abi_FeConstant_2243657065: an unchanged function differs from the section's"
    (read (editLoweredOf "contract_recv_abi_FeConstant_2243657065" (·.replace "eq v1 0.i256" "eq v1 1.i256")))
  errorsWith "a function of the section missing from the early record" "not in the record's `lowered`"
    (read (dropAtEnd "contract_recv_abi_FeConstant_2243657065"))
  -- a function that a pass of the memory legalization lists has a text before it
  errorsWith "a function of mem_legalize the early record dropped"
    "input: a function of the pass mem_legalize with no `lowered` text"
    (read (dropAtEnd "input"))
  -- a snapshot the handover reader cannot read: the error says which pass and function.  For a
  -- function the passes of the memory legalization do not list it is its `lowered` text
  errorsWith "an unreadable snapshot of the early record" s!"{startFrom}, function contract_runtime_root_FeConstant: "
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
  let .ok (_, _, _, _, r, h, h') := withKeccak low | fail "a function two passes changed: not read"
  unless r.keccakWords.runtime.map (·.name) == [fname] && r.keccakWords.init.isEmpty &&
      r.foldFresh.isEmpty && r.promoteMallocs.isEmpty && r.unitErasure.isEmpty do
    fail "a function two passes changed: the record of the early passes"
  unless Pre.check r h && (Pre.why r h).isNone do fail "a function two passes changed: Pre.check"
  accepts "a function two passes changed, the first leaving its text" h h'
  -- the first pass leaves another text: that is the split's input, which the split's check refuses
  let lowX := modObj "text" (modStr (·.replace "lt v1 4.i256" "lt v1 5.i256")) low
  let .ok (_, _, _, _, r₂, h₂, h'₂) := withKeccak lowX | fail "a function two passes changed: not read"
  unless h'₂.runtime.module.func? fname == h'.runtime.module.func? fname &&
      h₂.runtime.module.func? fname != h.runtime.module.func? fname do
    fail "a function two passes changed: the object before the split"
  rejects "a function two passes changed, the first leaving another text" "statements differ" h₂ h'₂
  unless !Pre.check r₂ h₂ && Pre.why r₂ h₂ == some ("keccak_words", "runtime", s!"{fname}: statements differ") do
    fail s!"a function two passes changed, the first leaving another text: Pre.why {repr (Pre.why r₂ h₂)}"
  -- the split's own output must be the section's
  let edgeOut := ((record.getObjValD "passes").getArrVal? (latePlace 8) |>.toOption.getD .null).getObjValD "steps"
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
  let read (f : Json → Json) : Except String (Early.Front.Rec × Early.Head.Rec × Early.Rec × Mem.Rec × Pre.Rec × H.Object × H.Object) :=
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

/-! ## A real `keccak_words` step: WETH9

WETH9 at `-O0` has one in each section (the function `keccak_words`, which `evm_keccak256_words`
becomes `alloca`, `mstore`s and `evm_keccak256`).  The reader reads it; the split is checked as
before; the early check accepts the pass (S11a) and refuses its mutants, giving the reason. -/

#eval show IO Unit from do
  let (text, _, r, h, h') ← loadFile wethPath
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
    let outFn := ((((record.getObjValD "passes").getArrVal? (latePlace 5) |>.toOption.getD .null).getObjValD "steps"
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
      let .ok (_, _, _, _, r', h₀, h₀') := objectsOf j'.compress | fail s!"WETH9 {sec}: {what}: not read"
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
  -- version 15 (`profile.passes` with five keys) is not read by either reader, nor are 6, 7, 8, 9, 10, 11, 12, 13, 14
  -- and 17
  for v in [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] do
    errorsWith s!"version {v}" s!"sidecar version {v}, not one of [4, 5, 16]"
      (obj (json.setObjVal! "version" (toJson v)))
    errorsWith s!"version {v} (machine IR's reader)" s!"sidecar version {v}, not one of [4, 5, 16]"
      (side (json.setObjVal! "version" (toJson v)))
  -- the placement record is read from version 16 only: both sections of this file's version 16 read,
  -- and no other version does, version 15 (the one before) among them
  for sec in ["init", "runtime"] do
    unless (placementOf text sec).isOk do fail s!"FeConstant: the placement record of {sec}"
    for v in [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] do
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
    -- the types are the text's own: a function that names an enum, a struct that holds one (H's
    -- reader reads them, the machine IR's has no enum) or a name no struct of the text has, and a
    -- struct field of a type it does not declare; and a text declares no object
    let named (ty : String) :=
      s!"\ntype @e = enum \{\n    #a,\n};\ntype @h = \{@e};\ntype @e2 = \{i256};\nfunc private %g(v0.{ty}) \{\n    block0:\n        evm_stop;\n}{func}"
    unless (read (replaceFirst · func (named "i256"))).isOk do fail s!"{what}: an enum no function names"
    unless (read (replaceFirst · func (named "@e2"))).isOk do fail s!"{what}: a struct named like the enum's"
    for ty in ["@e", "*@e", "@h", "[@h; 2]", "objref<@h>"] do
      if what == "source_ir" then
        unless (read (replaceFirst · func (named ty))).isOk do fail s!"{what}: a function that names {ty}"
      else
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

/-! ## The first four passes: the texts that go into an object, and the others, kept

A snapshot of `lowered` or of a step of the four passes of the memory legalization is checked for its
JSON shape and kept as strings (`PreSteps.mem`): its text has aggregate instructions, which the
handover reader reads since H has aggregates.  What is read into an object is each function's text
just before `fold_fresh`, the last that the four passes list, else its `lowered` text, and the texts
the four steps of the memory legalization put back (`PreSteps.memChanged`, below); the other texts,
among them the outputs between the rewrite and the cleanup, are not read. -/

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
    ((((record.getObjValD "passes").getArrVal? (latePlace i)).toOption.getD .null).getObjValD "steps"
      |>.getArr?.toOption.getD #[]).toList.map fun st =>
      (st.getObjValAs? String "kind" |>.toOption.getD "",
        snapsOf (.arr ((st.getObjValD "funcs").getArr?.toOption.getD #[] |>.map (·.getObjValD "out"))))
  let kept (l : List RawSnap) := l.map fun s => (s.name, s.text, s.insts)
  let startSnaps := Json.arr (((record.getObjValD "lowered").getArr?.toOption.getD #[]).map fun f =>
    loweredSnap record ((f.getObjValAs? String "func").toOption.getD ""))
  unless kept pre.mem.lowered == snapsOf startSnaps && pre.mem.lowered.length == 53 do
    fail "FeConstant runtime: the kept snapshots of the functions the memory legalization starts from"
  unless kept pre.early.lowered == snapsOf (record.getObjValD "lowered") && pre.early.lowered.length == 53 do
    fail "FeConstant runtime: the kept `lowered` snapshots"
  unless kept pre.mem.legalizeEdgeSplit == (stepsOf 0).flatMap (·.2) &&
      kept pre.mem.memLegalize == (stepsOf 1).flatMap (·.2) &&
      pre.mem.memCleanup.map (fun (k, fs) => (k, kept fs)) == stepsOf 2 &&
      kept pre.mem.rawMemoryCleanup == (stepsOf 3).flatMap (·.2) do
    fail "FeConstant runtime: the kept steps of the first four passes"
  unless pre.mem.legalizeEdgeSplit.isEmpty && pre.mem.memLegalize.length == 17 &&
      pre.mem.memCleanup.map (fun (k, fs) => (k, fs.length)) == [("dead_slots", 1), ("mem_adce", 17)] &&
      pre.mem.rawMemoryCleanup.isEmpty do
    fail s!"FeConstant runtime: the steps of the first four passes: {pre.mem.memCleanup.map (·.1)}"
  -- each function's text before `fold_fresh` is the one of its last listing (else of `lowered`)
  for s in pre.mem.lowered do
    let .ok snap := parseRawSnap "t" (foldSnap record s.name) | fail s!"{s.name}: not a snapshot"
    match snap.read "t" with
    | .ok f => unless pre.beforeFold.find? (·.name == s.name) == some f do fail s!"{s.name}: the text before fold_fresh"
    | .error e => fail s!"{s.name}: the text before fold_fresh: {e}"
  unless pre.beforeFold.map (·.name) == pre.mem.lowered.map (·.name) do fail "the functions before fold_fresh"
  -- an instruction the handover reader does not read, in a text that goes into no object (the
  -- output of `mem_legalize`, the first of `dead_slots`'s, which `mem_adce`'s follows): read, whatever
  -- the text is
  let agg (t : String) : String :=
    t.replace "block0:\n" "block0:\n        v9999.i256 = frobnicate 1.i256;\n"
  for (what, e) in [("an unreadable instruction in the first output of mem_legalize", editStep 1 0 agg),
      ("no function in it", editStep 1 0 fun _ => ""),
      ("a declaration before it", editStep 1 0 ("target = \"evm-ethereum-osaka\"\n" ++ ·)),
      ("an unreadable instruction in the first output of dead_slots", editStep 2 0 agg),
      ("ids that do not match in the first output of mem_legalize",
        editStepSnap 1 0 (modObj "insts" fun _ => .arr #[]))] do
    unless (read e).isOk do fail s!"{what}: not read"
  -- the `lowered` text of a function `mem_legalize` lists goes into the record of the legalization
  -- (the text before it): read, and the error names the step, where it comes from and the function
  let fromLowered := s!"the text before mem_legalize, from {startFrom}, function input: "
  errorsWith "an unreadable instruction in the lowered text of a function mem_legalize lists"
    (fromLowered ++ "unsupported instruction frobnicate") (read (editLoweredOf "input" agg))
  errorsWith "an unreadable lowered text of a function mem_legalize lists" fromLowered
    (read (editLoweredOf "input" (· ++ "x")))
  -- the text before `fold_fresh` is read: an unreadable instruction in the last output of `mem_adce`
  -- (the first function its step lists), or in the `lowered` text of a function no pass lists;
  -- the error names the pass, the step and the function
  let adce0 := ((((record.getObjValD "passes").getArrVal? (latePlace 2) |>.toOption.getD .null).getObjValD "steps"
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
    s!"the text before fold_fresh, from {startFrom}, function contract_runtime_root_FeConstant: unsupported instruction frobnicate"
    (read (editLowered agg))
  -- (its text before `fold_fresh` is `mem_legalize`'s output, which has aggregates: it is read
  -- and is not the section's function)
  errorsWith "a legalization with no cleanup" "runtime: alloc__g03ed: an unchanged function differs from the section's"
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

/-! ## The record of the memory legalization

`Mem.Rec` from the sidecar: the functions each of the four steps lists, as they were before it.  Read
into the record (`PreSteps.memChanged`) and compared with a reading of the JSON by the record's rules:
the functions `legalize_edge_split` lists as `lowered` has them, those of `mem_legalize` and every
`dead_slots` or `mem_adce` step as they were after `legalize_edge_split` (its output if it lists the
function, else the `lowered` text), those of `mem_cfg_cleanup` as they were before their first such
step (the last output of an earlier step that lists them, else the text after `legalize_edge_split`),
those of `raw_memory_cleanup` as they were after `mem_cleanup`, each in the order of `lowered`.  The texts
the record is built from are read, and no other. -/

/-- The record of section `sec` of the sidecar `j`. -/
def recordOf (j : Json) (sec : String) : Json :=
  ((((j.getObjValD "sections").getArr?.toOption.getD #[]).find?
    (·.getObjValAs? String "name" == .ok sec)).getD .null).getObjValD "lowering"
    |>.getObjValD "pre_machine_steps"

/-- The snapshots of the function `n` that the first `k` passes of a record list, in order, leaving out
    the steps of the kind `skip`. -/
def outsBeforeK (skip : String) (k : Nat) (rec : Json) (n : String) : List Json :=
  ((((rec.getObjValD "passes").getArr?.toOption.getD #[]).toList.drop plEdgeSplit).take k).flatMap fun p =>
    ((p.getObjValD "steps").getArr?.toOption.getD #[]).toList.flatMap fun st =>
      if st.getObjValAs? String "kind" == .ok skip then [] else
      (((st.getObjValD "funcs").getArr?.toOption.getD #[]).toList.map (·.getObjValD "out")).filter
        (·.getObjValAs? String "func" == .ok n)

/-- The snapshots of the function `n` that the first `k` passes of a record list, in order. -/
def outsBefore (k : Nat) (rec : Json) (n : String) : List Json := outsBeforeK "" k rec n

/-- The snapshot of the function `n` just before pass `k`: the last the passes before it list, else
    its `lowered` one. -/
def snapBefore (k : Nat) (rec : Json) (n : String) : Json :=
  (outsBefore k rec n).getLast?.getD (loweredSnap rec n)

/-- The snapshot of the function `n` just before its first `mem_cfg_cleanup` step: the last that the
    passes before `mem_cleanup`, and the steps of `mem_cleanup` of the other kinds, list. -/
def snapBeforeCfg (rec : Json) (n : String) : Json :=
  (outsBeforeK "mem_cfg_cleanup" 3 rec n).getLast?.getD (loweredSnap rec n)

/-- The function the snapshot `j` holds, read. -/
def readSnap (j : Json) : IO HFunc :=
  match (do (← parseRawSnap "t" j).read "t" : Except String HFunc) with
  | .ok f => pure f
  | .error e => fail s!"a snapshot: {e}"

/-- The names the steps of the record `rec` list, each once, in the order of `lowered`: those of the
    pass `k` whose kind satisfies `keep`. -/
def listedNames (rec : Json) (k : Nat) (keep : String → Bool) : List String :=
  let listed :=
    ((((rec.getObjValD "passes").getArrVal? (latePlace k)).toOption.getD .null).getObjValD "steps"
      |>.getArr?.toOption.getD #[]).toList.flatMap fun st =>
      if keep ((st.getObjValAs? String "kind").toOption.getD "") then
        ((st.getObjValD "funcs").getArr?.toOption.getD #[]).toList.map fun f =>
          (f.getObjValD "out").getObjValAs? String "func" |>.toOption.getD ""
      else []
  ((rec.getObjValD "lowered").getArr?.toOption.getD #[]).toList.filterMap fun f =>
    (f.getObjValAs? String "func").toOption.filter listed.contains

/-- The names of a set of passes, each once, in the order of `lowered`. -/
def listedNamesOf (rec : Json) (ks : List (Nat × (String → Bool))) : List String :=
  let listed := ks.flatMap fun (k, keep) => listedNames rec k keep
  ((rec.getObjValD "lowered").getArr?.toOption.getD #[]).toList.filterMap fun f =>
    (f.getObjValAs? String "func").toOption.filter listed.contains

/-- What the record `rec` says the four steps changed, by the rules above: the functions of
    `legalize_edge_split`, of the composite step, of `mem_cfg_cleanup` and of `raw_memory_cleanup`. -/
def expectedMem (rec : Json) : IO (List HFunc × List HFunc × List HFunc × List HFunc) := do
  let all (_ : String) := true
  let stmt (k : String) := k != "mem_cfg_cleanup"
  let of (ks : List (Nat × (String → Bool))) (snap : String → Json) : IO (List HFunc) :=
    (listedNamesOf rec ks).mapM fun n => readSnap (snap n)
  return (← of [(0, all)] (snapBefore 0 rec), ← of [(1, all), (2, stmt)] (snapBefore 1 rec),
    ← of [(2, (· == "mem_cfg_cleanup"))] (snapBeforeCfg rec), ← of [(3, all)] (snapBefore 3 rec))

/-- The fixtures that have a record of the memory legalization, with the number of functions each of
    its four steps lists in the constructor and in the runtime section.  `ZeroOptionC`
    (`top265-O0/zero_option_result/C`) has the whole chain in two functions of its runtime: split,
    rewritten, cleaned and its empty blocks removed. -/
def memFixtures : List (String × String × List (Nat × Nat × Nat × Nat)) :=
  [("FeConstant", path "FeConstant", [(0, 0, 0, 0), (0, 17, 0, 0)]),
   ("FeScalarStore", path "FeScalarStore", [(0, 2, 0, 0), (0, 21, 0, 0)]),
   ("FeERC20", path "FeERC20", [(0, 16, 0, 0), (0, 59, 0, 0)]),
   ("WETH9", wethPath, [(0, 14, 0, 0), (0, 97, 0, 0)]),
   ("StorageOther", path "StorageOther", [(0, 0, 0, 0), (0, 0, 0, 0)]),
   ("Aborter", path "Aborter", [(0, 0, 0, 0), (0, 2, 0, 0)]),
   ("ZeroOptionC", path "ZeroOptionC", [(0, 0, 0, 0), (2, 20, 2, 0)])]

#eval show IO Unit from do
  for (n, file, counts) in memFixtures do
    let (text, m, _, _, _) ← loadFile file
    let .ok json := Json.parse text | fail s!"{n}: not JSON"
    for (sec, get, cs) in [("init", (·.init : Pre.Changed → List HFunc), counts[0]!),
        ("runtime", (·.runtime : Pre.Changed → List HFunc), counts[1]!)] do
      let (lesFs, mlFs, cfgFs, rawFs) ← expectedMem (recordOf json sec)
      unless get m.legalizeEdgeSplit == lesFs && get m.memLegalize == mlFs && get m.memCfgCleanup == cfgFs &&
          get (rawFirst m) == rawFs do
        fail s!"{n} {sec}: the record of the memory legalization is not the JSON's"
      let got := ((get m.legalizeEdgeSplit).length, (get m.memLegalize).length, (get m.memCfgCleanup).length,
        (get (rawFirst m)).length)
      unless got == cs do fail s!"{n} {sec}: functions per step {got}, not {cs}"

/-- The reading of every `lowered` text of a section of a sidecar. -/
def loweredFuncs (text sec : String) : IO (List HFunc) := do
  let .ok (pre, _) := preOf text sec | fail s!"{sec}: no record"
  match pre.mem.lowered.mapM (·.read "lowered") with
  | .ok fs => pure fs
  | .error e => fail s!"{sec}: a lowered text: {e}"

/-! The object before the memory legalization, `Mem.Rec.before` of the record and the object before
`fold_fresh`, is the object one gets by reading every `lowered` text: each section's functions are
the `lowered` texts' (the sections are the object before `fold_fresh`'s, whose functions are in the
order of `source_ir`, which is not the order of `lowered`: `HSection.update` puts them in by name). -/

#eval show IO Unit from do
  for (n, file, counts) in memFixtures do
    let (text, m, r, h, _) ← loadFile file
    let h₀ := r.before h
    let lowInit ← loweredFuncs text "init"
    let lowRuntime ← loweredFuncs text "runtime"
    unless lowInit.length == h₀.init.module.funcs.length && lowRuntime.length == h₀.runtime.module.funcs.length do
      fail s!"{n}: the sections and `lowered` have different numbers of functions"
    let low : H.Object := ⟨h₀.init.update lowInit, h₀.runtime.update lowRuntime⟩
    unless decide (m.before h₀ = low) do
      fail s!"{n}: the object before the memory legalization is not the one of the lowered texts"
    -- it is the object before `fold_fresh` where no step lists a function, and not where one does
    unless decide (m.before h₀ = h₀) == (counts.all fun (a, b, c, d) => a + b + c + d == 0) do
      fail s!"{n}: the object before the memory legalization and the one before fold_fresh"

/-! ## What the record's texts are read from, and what is an error -/

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let record := recordOf json "runtime"
  let read (f : Json → Json) := preOfJson (editRecord "runtime" f json) "runtime"
  let agg (t : String) : String :=
    t.replace "block0:\n" "block0:\n        v9999.i256 = frobnicate 1.i256;\n"
  let noIds := modObj "insts" fun _ => .arr #[]
  let editText (f : String → String) := modObj "text" (modStr f)
  let step (kind : String) (i : Nat) (outs : List Json) : Json → Json :=
    editPass i (modObj "steps" fun _ => .arr #[stepOf kind outs])
  let noSteps (i : Nat) : Json → Json := editPass i (modObj "steps" fun _ => .arr #[])
  let les (outs : List Json) := step "legalize_edge_split" 0 outs
  -- `raw_memory_cleanup` has a step only at the profile `speed` or `size`
  let rawStep (outs : List Json) : Json → Json :=
    fun j => modObj "profile" (fun _ => .str "speed") (step "cfg_cleanup" 3 outs j)
  -- the raw cleanup's texts are read as an unread step, not a reader error: its first pass's listing is the result
  let readRaw (f : Json → Json) : Except String PreSteps := (read f).bind fun pre => (pre.listedAt plRaw).map fun _ => pre
  let snapOf (n : String) := loweredSnap record n
  let lastOf (n : String) := foldSnap record n
  let firstOf (pass step : Nat) := (((((record.getObjValD "passes").getArrVal? (latePlace pass) |>.toOption.getD .null).getObjValD
    "steps" |>.getArrVal? step |>.toOption.getD .null).getObjValD "funcs" |>.getArrVal? 0 |>.toOption.getD .null)
    |>.getObjValD "out" |>.getObjValAs? String "func" |>.toOption.getD "")
  -- the first function `mem_legalize` lists and the first `mem_adce` lists: `input`, whose text the
  -- cleanup changes
  unless firstOf 1 0 == "input" && firstOf 2 1 == "input" && snapOf "input" != lastOf "input" do
    fail "FeConstant: the functions the tests start from"
  -- the record is the JSON's by the record's rules, whatever the steps list
  let sameAsJson (what : String) (f : Json → Json) : IO PreSteps := do
    let .ok pre := read f | fail s!"{what}: not read"
    let (l, c, g, r) ← expectedMem (f record)
    unless (memChangedOf pre).legalizeEdgeSplit == l && (memChangedOf pre).memLegalize == c &&
        (memChangedOf pre).memCfgCleanup == g && (memChangedOf pre).rawMemoryCleanup == r do
      fail s!"{what}: the record is not the JSON's"
    pure pre
  let pre ← sameAsJson "the record as it is" id
  unless (memChangedOf pre).legalizeEdgeSplit.isEmpty && (memChangedOf pre).memLegalize.length == 17 &&
      (memChangedOf pre).rawMemoryCleanup.isEmpty do fail "FeConstant runtime: the record"
  -- `legalize_edge_split` lists `size` and `input`: they are put back in the order of `lowered`, as
  -- `lowered` has them; `mem_legalize` starts `input` from the output of the split (here the text the
  -- cleanup leaves, which is not its `lowered` text) and `size` from its `lowered` text
  let pre ← sameAsJson "legalize_edge_split lists two functions" (les [snapOf "size", lastOf "input"])
  unless (memChangedOf pre).legalizeEdgeSplit == [← readSnap (snapOf "input"), ← readSnap (snapOf "size")] do
    fail "legalize_edge_split lists two functions: the record"
  unless (memChangedOf pre).memLegalize.find? (·.name == "input") == some (← readSnap (lastOf "input")) &&
      (memChangedOf pre).memLegalize.find? (·.name == "size") == some (← readSnap (snapOf "size")) do
    fail "legalize_edge_split lists two functions: the texts mem_legalize starts from"
  -- `raw_memory_cleanup` lists `input`: it starts from the text the cleanup left, and the object
  -- before `fold_fresh` has the pass's output
  let pre ← sameAsJson "raw_memory_cleanup lists a function" (rawStep [snapOf "input"])
  unless (memChangedOf pre).rawMemoryCleanup == [← readSnap (lastOf "input")] &&
      pre.beforeFold.find? (·.name == "input") == some (← readSnap (snapOf "input")) do
    fail "raw_memory_cleanup lists a function: the record"
  -- it starts from the output of the last pass before it that lists the function: `mem_legalize`,
  -- and `legalize_edge_split`
  let pre ← sameAsJson "raw_memory_cleanup after mem_legalize" (fun j => rawStep [snapOf "input"] (noSteps 2 j))
  unless (memChangedOf pre).rawMemoryCleanup == [← readSnap (snapBefore 2 record "input")] do
    fail "raw_memory_cleanup after mem_legalize: the record"
  let pre ← sameAsJson "raw_memory_cleanup after legalize_edge_split"
    (fun j => rawStep [snapOf "input"] (les [lastOf "input"] (noSteps 1 (noSteps 2 j))))
  unless (memChangedOf pre).rawMemoryCleanup == [← readSnap (lastOf "input")] &&
      (memChangedOf pre).legalizeEdgeSplit == [← readSnap (snapOf "input")] && (memChangedOf pre).memLegalize.isEmpty do
    fail "raw_memory_cleanup after legalize_edge_split: the record"
  let dropFrom (i j : Nat) (n : String) : Json → Json :=
    editPass i (modObj "steps" (modIdx j (modObj "funcs" fun
      | .arr xs => .arr (xs.filter fun e => (e.getObjValD "out").getObjValAs? String "func" != .ok n)
      | x => x)))
  -- `mem_cfg_cleanup` lists `input`: it starts from the text the statement steps left, which is also the
  -- last text there is, and the composite step is as before (the cleanup's statement steps list it)
  let cfgStep (outs : List Json) : Json → Json :=
    editPass 2 (modObj "steps" fun | .arr ss => .arr (ss.push (stepOf "mem_cfg_cleanup" outs)) | j => j)
  let pre ← sameAsJson "mem_cfg_cleanup lists a function" (cfgStep [lastOf "input"])
  unless (memChangedOf pre).memCfgCleanup == [← readSnap (lastOf "input")] && (memChangedOf pre).memLegalize.length == 17 do
    fail "mem_cfg_cleanup lists a function: the record"
  -- a function only `mem_cfg_cleanup` lists is not in the composite step, and starts from its `lowered` text
  let pre ← sameAsJson "only mem_cfg_cleanup lists a function"
    (fun j => cfgStep [lastOf "input"] (dropFrom 1 0 "input" (dropFrom 2 0 "input" (dropFrom 2 1 "input" j))))
  unless (memChangedOf pre).memCfgCleanup == [← readSnap (snapOf "input")] && (memChangedOf pre).memLegalize.length == 16 do
    fail "only mem_cfg_cleanup lists a function: the record"
  -- `raw_memory_cleanup` after `mem_cfg_cleanup` starts from the output of the cleanup step
  let pre ← sameAsJson "raw_memory_cleanup after mem_cfg_cleanup" (fun j => rawStep [snapOf "input"] (cfgStep [lastOf "input"] j))
  unless (memChangedOf pre).rawMemoryCleanup == [← readSnap (lastOf "input")] do
    fail "raw_memory_cleanup after mem_cfg_cleanup: the record"
  -- the composite step lists the functions of `mem_legalize` and of `mem_cleanup`, each once
  for (what, f, count) in [
      ("mem_legalize does not list `size`", dropFrom 1 0 "size", 17),
      ("no step of mem_cleanup lists `size`", dropFrom 2 0 "size" ∘ dropFrom 2 1 "size", 17),
      ("only mem_cleanup lists the functions", noSteps 1, 17),
      ("only mem_legalize lists the functions", noSteps 2, 17),
      ("neither lists `size`", dropFrom 1 0 "size" ∘ dropFrom 2 0 "size" ∘ dropFrom 2 1 "size", 16)] do
    let pre ← sameAsJson what f
    unless (memChangedOf pre).memLegalize.length == count do
      fail s!"{what}: {(memChangedOf pre).memLegalize.length} functions in the composite step, not {count}"
  -- an unreadable text is an error naming the step it is the text before, where it comes from and
  -- the function.  The three places a text is read from for a step:
  let from_ (pass where_ : String) := s!"the text before {pass}, from {where_}, function input: "
  let noIdsErr := "snapshot of input: instruction ids do not match its lines"
  let unsupported := "unsupported instruction frobnicate"
  let lesOut := from_ "mem_legalize" "pass legalize_edge_split, step legalize_edge_split"
  for (what, res, sub) in [
      -- `legalize_edge_split`: the `lowered` text
      ("legalize_edge_split: an unsupported instruction",
        read (fun j => editLoweredOf "input" agg (les [snapOf "input"] j)),
        from_ "legalize_edge_split" startFrom ++ unsupported),
      ("legalize_edge_split: an unreadable text",
        read (fun j => editLoweredOf "input" (· ++ "x") (les [snapOf "input"] j)),
        from_ "legalize_edge_split" startFrom),
      ("legalize_edge_split: ids that do not match",
        read (fun j => editLoweredSnapOf "input" noIds (les [snapOf "input"] j)),
        from_ "legalize_edge_split" startFrom ++ noIdsErr),
      -- `mem_legalize` (the composite step): the `lowered` text, or the output of `legalize_edge_split`
      ("mem_legalize: an unsupported instruction in the lowered text",
        read (editLoweredOf "input" agg), from_ "mem_legalize" startFrom ++ unsupported),
      ("mem_legalize: ids that do not match in the lowered text",
        read (editLoweredSnapOf "input" noIds), from_ "mem_legalize" startFrom ++ noIdsErr),
      ("mem_legalize: an unsupported instruction in the output of legalize_edge_split",
        read (les [editText agg (snapOf "input")]), lesOut ++ unsupported),
      ("mem_legalize: an unreadable output of legalize_edge_split",
        read (les [editText (· ++ "x") (snapOf "input")]), lesOut),
      ("mem_legalize: ids that do not match in the output of legalize_edge_split",
        read (les [noIds (snapOf "input")]), lesOut ++ noIdsErr),
      ("mem_legalize: a function only mem_cleanup lists",
        read (fun j => les [editText agg (snapOf "input")] (dropFrom 1 0 "input" j)), lesOut ++ unsupported),
      -- `mem_cfg_cleanup`: the last output of the passes before it that list the function, `mem_cleanup`'s
      -- statement steps among them, else the text after `legalize_edge_split` (here `lowered`'s)
      ("mem_cfg_cleanup: an unsupported instruction in the last output of mem_adce",
        read (fun j => cfgStep [lastOf "input"] (editStep 2 1 agg j)),
        from_ "mem_cfg_cleanup" "pass mem_cleanup, step mem_adce" ++ unsupported),
      ("mem_cfg_cleanup: ids that do not match in the last output of mem_adce",
        read (fun j => cfgStep [lastOf "input"] (editStepSnap 2 1 noIds j)),
        from_ "mem_cfg_cleanup" "pass mem_cleanup, step mem_adce" ++ noIdsErr),
      ("mem_cfg_cleanup: an unsupported instruction in the lowered text of a function only it lists",
        read (fun j => cfgStep [lastOf "input"] (editLoweredOf "input" agg
          (dropFrom 1 0 "input" (dropFrom 2 0 "input" (dropFrom 2 1 "input" j))))),
        from_ "mem_cfg_cleanup" startFrom ++ unsupported),
      -- `raw_memory_cleanup`: the last output of the passes before it that list the function, else
      -- the `lowered` text
      ("raw_memory_cleanup: an unsupported instruction in the last output of mem_adce",
        readRaw (fun j => rawStep [lastOf "input"] (editStep 2 1 agg j)),
        from_ "cfg_cleanup" "pass mem_cleanup, step mem_adce" ++ unsupported),
      ("raw_memory_cleanup: ids that do not match in the last output of mem_adce",
        readRaw (fun j => rawStep [lastOf "input"] (editStepSnap 2 1 noIds j)),
        from_ "cfg_cleanup" "pass mem_cleanup, step mem_adce" ++ noIdsErr),
      ("raw_memory_cleanup: an unsupported instruction in the output of mem_legalize",
        readRaw (fun j => rawStep [snapOf "input"] (editStep 1 0 agg (noSteps 2 j))),
        from_ "cfg_cleanup" "pass mem_legalize, step mem_legalize" ++ unsupported),
      ("raw_memory_cleanup: an unsupported instruction in the output of legalize_edge_split",
        readRaw (fun j => rawStep [snapOf "input"] (les [editText agg (snapOf "input")] (noSteps 1 (noSteps 2 j)))),
        from_ "cfg_cleanup" "pass legalize_edge_split, step legalize_edge_split" ++ unsupported),
      ("raw_memory_cleanup: an unsupported instruction in the lowered text",
        readRaw (fun j => rawStep [snapOf "input"] (editLoweredOf "input" agg (noSteps 1 (noSteps 2 j)))),
        from_ "cfg_cleanup" startFrom ++ unsupported)] do
    errorsWith what sub res
  -- a text that goes into no object is not read: the output of `mem_legalize`, and the first of
  -- `dead_slots`'s (`mem_adce`'s follows); with `raw_memory_cleanup` listing the function after the
  -- cleanup it is `mem_adce`'s output that is read, not these
  for (what, f) in [("the output of mem_legalize", editStep 1 0 agg),
      ("the output of dead_slots", editStep 2 0 agg),
      ("the output of mem_legalize, raw_memory_cleanup after the cleanup",
        fun j => rawStep [lastOf "input"] (editStep 1 0 agg j))] do
    unless (read f).isOk do fail s!"{what}: not read"
  -- a function a step lists, that `lowered` lacks
  let lacking := dropAtEnd "input"
  for (what, f, pass) in [
      ("legalize_edge_split", fun j => lacking (les [snapOf "input"] (noSteps 1 (noSteps 2 j))), "legalize_edge_split"),
      ("mem_cleanup", fun j => lacking (noSteps 1 j), "mem_cleanup"),
      ("mem_cfg_cleanup", fun j => lacking (cfgStep [lastOf "input"] (noSteps 1 (noSteps 2 j))), "mem_cleanup"),
      ("raw cleanup", fun j => lacking (rawStep [snapOf "input"] (noSteps 1 (noSteps 2 j))), "cfg_cleanup")] do
    errorsWith s!"{what} lists a function that lowered lacks" s!"input: a function of the pass {pass} with no `lowered` text"
      (read f)

/-! ## `Mem.check`

The composite step (`mem_legalize` with its cleanup) is checked by `MemLeg.checkUpdate` (tier 2b);
the other two steps accept only an empty step.  At `-O0` the composite step is the only step with
functions in every fixture.  FeConstant, FeScalarStore, FeERC20, WETH9 and Aborter (`never_returning_recv_returns`:
`input` and `size`, review 53's examples) are accepted (as is StorageOther, which has no step): WETH9's
`init` function `encode_calldata` loads an aggregate, which tier 2a refused (`terminator differs`). -/

/-- What `Mem.why` says of each fixture's record: `none` for an accepted one. -/
def memVerdicts : List (String × Option (String × String × String)) :=
  [("FeConstant", none), ("FeScalarStore", none),
   ("FeERC20", none),
   ("WETH9", none),
   ("StorageOther", none), ("Aborter", none)]

#eval show IO Unit from do
  let empty : Mem.Rec := ⟨⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩, Group.empty Group.rawPasses⟩
  let firstOf (c : Pre.Changed) : Option (String × String) :=
    (c.init.head?.map fun f => ("init", f.name)) <|> (c.runtime.head?.map fun f => ("runtime", f.name))
  -- the function a refusal names: the reason starts with it, after the step kind for the pass of a group (`cfg_cleanup`)
  let named (pass d : String) : String := ((d.splitOn ": ").drop (if pass == "cfg_cleanup" then 1 else 0)).head!
  for (n, file, _) in memFixtures.filter (·.1 != "ZeroOptionC") do
    let (_, m, r, h, _) ← loadFile file
    let h₀ := r.before h
    let some verdict := memVerdicts.lookup n | fail s!"{n}: no verdict"
    -- four empty steps are accepted, whatever the object
    unless Mem.check empty h₀ && (Mem.why empty h₀).isNone && empty.isEmpty do fail s!"{n}: an empty record is refused"
    -- the real record: accepted or refused as above, and the diagnostic agrees with the check
    unless Mem.check m h₀ == verdict.isNone do fail s!"{n}: Mem.check {Mem.check m h₀}"
    unless Mem.why m h₀ == verdict do fail s!"{n}: Mem.why {repr (Mem.why m h₀)}"
    if m.isEmpty then continue
    -- the composite step is the only step with functions
    unless m.legalizeEdgeSplit.isEmpty && m.memCfgCleanup.isEmpty && Group.allEmpty m.rawMemoryCleanup do
      fail s!"{n}: another step lists functions"
    -- each of the other three steps refuses the functions of the composite step, with the first it lists
    -- (the two that have checkers give the reason, `S13.whyFunc`'s and `Tunnel.whyFunc`'s, after the
    -- function's name)
    let c := m.memLegalize
    for (k, m') in [("legalize_edge_split", { empty with legalizeEdgeSplit := c }),
        ("mem_cfg_cleanup", { empty with memCfgCleanup := c }),
        ("cfg_cleanup", { empty with rawMemoryCleanup := rawAt c })] do
      if Mem.check m' h₀ then fail s!"{n}: {k}: accepted"
      let named := (Mem.why m' h₀).map fun (k', sec, d) => (k', sec, named k' d)
      unless named == ((firstOf c).map fun (sec, f) => (k, sec, f)) do
        fail s!"{n}: {k}: Mem.why {repr (Mem.why m' h₀)}"
    -- the composite step on its own has the verdict of the record
    unless Mem.check { empty with memLegalize := c } h₀ == verdict.isNone &&
        Mem.why { empty with memLegalize := c } h₀ == verdict do
      fail s!"{n}: the composite step alone"
    -- all four list them: the objects after `legalize_edge_split`, after the composite step and after
    -- `mem_cfg_cleanup` have each function as the record has it, so those three accept (an equal pair is
    -- a split of nothing, a removal of no block, and the composite step's own pair is equal) and
    -- the first raw pass (`cfg_cleanup`) is the first to refuse
    unless (Mem.why ⟨c, c, c, rawAt c⟩ h₀).map (fun (k, sec, d) => (k, sec, named k d)) ==
        ((firstOf c).map fun (sec, f) => ("cfg_cleanup", sec, f)) do
      fail s!"{n}: all four steps list functions: Mem.why {repr (Mem.why ⟨c, c, c, rawAt c⟩ h₀)}"
    -- the checkers accept an empty step, whatever the object they get; the two empty ones refuse a step
    -- with a function; the composite one has the verdict (given the object after it)
    for h' in [h₀, h] do
      unless Mem.checkLegalizeEdgeSplit h' ⟨[], []⟩ && Mem.checkMemLegalize h' ⟨[], []⟩ &&
          Mem.checkMemCfgCleanup h' ⟨[], []⟩ && Group.check Group.rawPasses empty.rawMemoryCleanup h' do
        fail s!"{n}: a checker refuses an empty step"
      if Mem.checkLegalizeEdgeSplit h' c || Mem.checkMemCfgCleanup h' c || Group.check Group.rawPasses (rawAt c) h' then
        fail s!"{n}: a checker accepts a step with functions"
    unless Mem.checkMemLegalize h₀ c == verdict.isNone do fail s!"{n}: checkMemLegalize"
    -- a step that lists a function in the constructor section only is refused there
    match c.runtime.head? with
    | some f =>
      let ci : Pre.Changed := ⟨[f], []⟩
      unless (Mem.why { empty with rawMemoryCleanup := rawAt ci } h₀).map (fun (k, sec, d) => (k, sec, named k d)) ==
          some ("cfg_cleanup", "init", f.name) &&
          !Mem.check { empty with rawMemoryCleanup := rawAt ci } h₀ do
        fail s!"{n}: a step in the constructor section only"
    | none => pure ()

/-! ## The early record: the sixteen passes before the memory legalization

A record of version 11 starts with `start_decls`, `lowered` (every function just after the section's
functions are selected) and sixteen passes of the EVM pipeline, whose texts H does not read yet: they are
checked for their shape and kept as strings (`PreSteps.early`), and composed over `lowered` to the
functions the memory legalization starts from (`PreSteps.mem.lowered`).  At `-O0` `evm_legalize_cfg_cleanup`
lists every function. -/

#eval show IO Unit from do
  let text ← IO.FS.readFile (path "FeConstant")
  let .ok json := Json.parse text | fail "FeConstant: not JSON"
  let record := recordOf json "runtime"
  let read (f : Json → Json) := objectsOf (editRecord "runtime" f json).compress
  let readPre (f : Json → Json) := preOfJson (editRecord "runtime" f json) "runtime"
  let .ok pre := readPre id | fail "FeConstant: not read"
  -- the record, as it is
  unless pre.early.passes.map (·.kind) == passKinds.take plFold do fail "the early passes"
  unless pre.early.lowered.length == 53 && pre.early.startDecls.startsWith "target = " do fail "the early lowered"
  unless pre.early.passes.all (fun p => !p.behavior.isSome || behaviorKinds.contains p.kind) do
    fail "func_behavior is there only for the kinds that read it"
  let some cfg := pre.early.passes[startPass]? | fail "no pass"
  unless cfg.kind == "evm_legalize_cfg_cleanup" && cfg.steps.map (fun (k, fs) => (k, fs.length)) ==
      [("evm_legalize_cfg_cleanup", 53)] && (cfg.behavior.map (·.length)) == some 53 do
    fail "evm_legalize_cfg_cleanup lists every function and has the effects of every function"
  unless (pre.early.passes.filter (·.kind ∈ earlyNoStep)).all (·.steps.isEmpty) do fail "a prune has a step"
  -- composed, the early passes give the texts the memory legalization starts from
  unless pre.mem.lowered.map (·.name) == pre.early.lowered.map (·.name) &&
      pre.mem.lowered.all (fun s => (loweredSnap record s.name).getObjValAs? String "text" == .ok s.text) do
    fail "the functions the memory legalization starts from"
  unless pre.mem.lowered.map (·.text) != pre.early.lowered.map (·.text) do
    fail "the early passes changed no text"
  let snap := loweredSnap record "contract_runtime_root_FeConstant"
  let setSteps (i : Nat) (steps : List Json) := editEarly i (modObj "steps" fun _ => .arr steps.toArray)
  -- the passes are the sixteen, in order, of their kinds
  errorsWith "the first two early passes exchanged" "the pass dead_arg_elim stands where constref_specialize belongs"
    (read (modObj "passes" fun | .arr ps => .arr (#[ps[1]!, ps[0]!] ++ ps.extract 2 passKinds.length) | x => x))
  errorsWith "an unknown kind in an early pass" "the pass bogus stands where const_data belongs"
    (read (editEarly plConstData (modObj "kind" fun _ => .str "bogus")))
  errorsWith "a legalization pass among the early ones" "the pass legalize_edge_split stands where const_data belongs"
    (read (editEarly plConstData (modObj "kind" fun _ => .str "legalize_edge_split")))
  for (k, i) in (passKinds.take plFold).zipIdx do
    if earlyNoStep.contains k then continue
    errorsWith s!"a step of another kind in {k} (place {i})" s!"the step of the pass {k} is bogus"
      (read (setSteps i [stepOf "bogus" [snap]]))
    let sk := (stepKinds k).head!
    errorsWith s!"an empty step in {k}" s!"a step of the pass {k} lists no function" (read (setSteps i [stepOf sk []]))
    unless roundKinds.contains k do
      errorsWith s!"two steps in {k}" s!"the pass {k} has more than one step"
        (read (setSteps i [stepOf sk [snap], stepOf sk [snap]]))
    errorsWith s!"a function twice in a step of {k}" s!"{k} step: a function twice" (read (setSteps i [stepOf sk [snap, snap]]))
  for k in earlyNoStep do
    errorsWith s!"a step in {k}" s!"the pass {k} has a step" (read (setSteps (passKinds.idxOf k) [stepOf k [snap]]))
  errorsWith "facts in an early step" "a function step of evm_legalize_cfg_cleanup in the pass evm_legalize_cfg_cleanup has the fact known_bits"
    (read (editEarly startPass (modObj "steps" (modIdx 0 (modObj "funcs" (modIdx 0 (modObj "facts"
      (modObj "known_bits" fun _ => .arr #[.arr #[.num 1, .num 0, .num 0]])))))))) 
  -- the effects of every function, in the passes that read them (`behaviorKinds`), where they ran
  errorsWith "func_behavior in an early pass without" "the pass const_data has func_behavior"
    (read (editEarly plConstData (modObj "func_behavior" fun _ => .arr #[])))
  for i in [startPass, plAdce + 2] do
    unless (read (editEarly i (modObj "func_behavior" fun _ => .null))).isOk do
      fail s!"no func_behavior in the pass at place {i}, which lists it when it runs: not read"
  let behavior (f : Array Json → Array Json) : Json → Json :=
    editEarly startPass (modObj "func_behavior" fun | .arr rs => .arr (f rs) | x => x)
  errorsWith "a function without effects" "the func_behavior of the pass evm_legalize_cfg_cleanup does not name the functions"
    (read (behavior (·.extract 1 53)))
  errorsWith "effects of an unknown function" "the func_behavior of the pass evm_legalize_cfg_cleanup does not name the functions"
    (read (behavior fun rs => rs ++ #[(rs[0]!.setObjVal! "func" (.str "ghost"))]))
  errorsWith "effects of a function twice" "evm_legalize_cfg_cleanup func_behavior: a function twice"
    (read (behavior fun rs => rs.push rs[0]!))
  errors "an unknown key in an effect" (read (behavior (·.modify 0 (·.setObjVal! "extra" (.num 1)))))
  errors "an effect that is not a boolean" (read (behavior (·.modify 0 (·.setObjVal! "noreturn" (.num 1)))))
  errors "no key in an effect" (read (behavior (·.modify 0 (dropKey "mutates"))))
  -- the keys of a pass and the declarations
  for k in ["kind", "func_behavior", "decls", "added", "removed", "steps"] do
    errors s!"an early pass without {k}" (read (editEarly plConstData (dropKey k)))
    errors s!"a pass of the memory legalization without {k}" (read (editPass 0 (dropKey k)))
  errors "an early pass with another key" (read (editEarly plConstData (·.setObjVal! "extra" (.num 1))))
  errorsWith "decls a number" "the decls of the pass obj_lower are not a string"
    (read (editEarly plObjLower (modObj "decls" fun _ => .num 1)))
  unless (readPre (editEarly plObjLower (modObj "decls" fun _ => .str "x"))).isOk &&
      (readPre (editEarly plObjLower (modObj "decls" fun _ => .null))).isOk do
    fail "decls a string or null: not read"
  errors "start_decls missing" (read (dropKey "start_decls"))
  errors "start_decls a number" (read (modObj "start_decls" fun _ => .num 1))
  errors "an unknown key of the record" (read (·.setObjVal! "extra" (.num 1)))
  -- the passes of the memory legalization and after have none of `decls`, `added`, `removed`: for the three of the memory
  -- legalization, a reader error as for the passes after `evm_legalize`; for the raw cleanup's, an unread step
  for (i, k) in [(0, "legalize_edge_split"), (1, "mem_legalize"), (2, "mem_cleanup")] do
    errorsWith s!"decls in {k}" s!"the pass {k} changes the declarations" (read (editPass i (modObj "decls" fun _ => .str "x")))
    -- (a function that exists is an error of the composition first, a new one is not in the effects `mem_cleanup` lists)
    errors s!"added in {k}" (read (editPass i (modObj "added" fun _ => .arr #[snap])))
    errors s!"removed in {k}" (read (editPass i (modObj "removed" fun _ => .arr #[.str "input"])))
  for (i, k) in [(4, "fold_fresh"), (8, "edge_split")] do
    errorsWith s!"decls in {k}" s!"the pass {k} has decls" (read (editPass i (modObj "decls" fun _ => .str "x")))
    errorsWith s!"added in {k}" s!"the pass {k} adds or drops a function" (read (editPass i (modObj "added" fun _ => .arr #[snap])))
    errorsWith s!"removed in {k}" s!"the pass {k} adds or drops a function"
      (read (editPass i (modObj "removed" fun _ => .arr #[.str "input"])))
  -- the functions of a pass against the functions before it
  errorsWith "a step lists a function the record lacks" "ghost: a function of the pass evm_legalize_cfg_cleanup with no `lowered` text"
    (read (editEarly startPass (modObj "steps" (modIdx 0 (modObj "funcs" (modIdx 0 (modObj "out"
      (·.setObjVal! "func" (.str "ghost")))))))))
  errorsWith "a function dropped that does not exist" "nope: a function the pass post_validate_prune drops, which does not exist"
    (read (dropAtEnd "nope"))
  errorsWith "a function dropped and listed by the pass" "contract_runtime_root_FeConstant: a function of the pass evm_legalize_cfg_cleanup with no `lowered` text"
    (read (editEarly startPass (modObj "removed" fun _ => .arr #[.str "contract_runtime_root_FeConstant"])))
  errorsWith "a function added that exists" "contract_runtime_root_FeConstant: a function the pass constref_specialize adds, which exists"
    (read (editEarly 0 (modObj "added" fun _ => .arr #[snap])))
  errorsWith "a function added twice" "constref_specialize added: a function twice"
    (read (editEarly 0 (modObj "added" fun _ => .arr #[snap, snap])))
  errorsWith "a function dropped twice" "post_validate_prune removed: a function twice"
    (read (editEarly plPostPrune (modObj "removed" fun _ => .arr #[.str "input", .str "input"])))
  -- a function added is a function of the section's record, and the section lacks it; one dropped
  -- and one of the section's is missing from the record
  let other := modObj "text" (modStr (·.replace "%contract_runtime_root_FeConstant(" "%other(")) (snap.setObjVal! "func" (.str "other"))
  let addEffects (i : Nat) : Json → Json :=
    editEarly i (modObj "func_behavior" fun | .arr rs => .arr (rs.push (rs[0]!.setObjVal! "func" (.str "other"))) | x => x)
  let addOther := fun j => addEffects (plEdgeSplit + 2) (addEffects (plAdce + 2) (addEffects startPass (editEarly 0 (modObj "added" fun _ => .arr #[other]) j)))
  match readPre addOther with
  | .ok p => unless p.mem.lowered.length == 54 && p.mem.lowered.getLast?.map (·.name) == some "other" &&
        p.early.passes.head?.map (·.added.map (·.name)) == some ["other"] do fail "a function added: the record"
  | .error e => fail s!"a function added: not read: {e}"
  errorsWith "a function added that the section lacks" "other: an unchanged function differs from the section's" (read addOther)
  -- a function no early pass lists has its `lowered` text as the text the memory legalization starts from,
  -- and H must read it (at `-O0` every function is listed, at `-O1` and `-Os` some are not): an unreadable
  -- one is an error that names the function
  let rawOther := modObj "text" (modStr fun t => (t.replace "%contract_runtime_root_FeConstant(" "%other(").replace
    "block0:\n" "block0:\n        v9999.i256 = frobnicate 1.i256;\n") (snap.setObjVal! "func" (.str "other"))
  errorsWith "a function whose raw lowered text H cannot read"
    "the text before fold_fresh, from lowered, function other: unsupported instruction frobnicate"
    (readPre fun j => addEffects (plEdgeSplit + 2) (addEffects (plAdce + 2) (addEffects startPass
      (modObj "lowered" (fun | .arr xs => .arr (xs.push rawOther) | x => x) j))))
  -- a text an early pass leaves and a later one replaces is not read
  unless (read (editEarly (plConstData + 3) (modObj "steps" (modIdx 0 (modObj "funcs" (modIdx 0 (modObj "out"
      (modObj "text" (modStr (· ++ "x")))))))))).isOk do
    fail "an early text that a later pass replaces: read"

/-! ## `mem_cfg_cleanup`: the empty blocks `CfgCleanup` removes

`ZeroOptionC` is `top265-O0/zero_option_result/C` at corpus v17 (`S13Tests/ZeroOptionC.O0.sidecar.json`):
two functions of its runtime, `__C_recv_0_0` and `__C_recv_0_1`, go through every step: the split of
their critical edges, the rewrite and its statement cleanup, and a `mem_cfg_cleanup` step that removes
the empty blocks left (`__C_recv_0_1`: `block16` and `block17`, with the `phi` of `block2` and a
`br_table` retargeted).  `Mem.checkMemCfgCleanup` accepts the step on the object after it, which is
the object before `raw_memory_cleanup`; `Mem.check` accepts the whole record (the composite step reads
these functions' aggregate `phi`s, tier 3).  Mutants of the object after the step are
refused with `Tunnel.whyFunc`'s reason. -/

#eval show IO Unit from do
  let (_, m, r, h, _) ← load "ZeroOptionC"
  let h₀ := r.before h
  let h₃ := Group.before m.rawMemoryCleanup h₀
  let h₂ := m.memCfgCleanup.before h₃
  let h₁ := m.memLegalize.before h₂
  unless m.memCfgCleanup.init.isEmpty && m.memCfgCleanup.runtime.map (·.name) == ["__C_recv_0_0", "__C_recv_0_1"] do
    fail "ZeroOptionC: the functions the step lists"
  unless m.legalizeEdgeSplit.runtime.map (·.name) == ["__C_recv_0_0", "__C_recv_0_1"] do
    fail "ZeroOptionC: legalize_edge_split lists other functions"
  -- the accepted steps
  unless Mem.checkLegalizeEdgeSplit h₁ m.legalizeEdgeSplit do fail "ZeroOptionC: legalize_edge_split rejected"
  unless Mem.checkMemCfgCleanup h₃ m.memCfgCleanup do
    fail s!"ZeroOptionC: mem_cfg_cleanup rejected: {repr (Mem.whyMemCfgCleanup h₃ m.memCfgCleanup)}"
  unless (Mem.whyMemCfgCleanup h₃ m.memCfgCleanup).isNone do fail "ZeroOptionC: why disagrees"
  -- the whole record is accepted: the composite step reads these functions (their aggregate `phi`s)
  unless Mem.check m h₀ do fail "ZeroOptionC: Mem.check refuses"
  unless (Mem.why m h₀).isNone do fail "ZeroOptionC: why disagrees"
  -- the object after `mem_cfg_cleanup` has fewer blocks in each listed function, the one before it the
  -- composite step's output
  for f in m.memCfgCleanup.runtime do
    let some f' := h₃.runtime.module.func? f.name | fail s!"{f.name}: not in the object"
    unless f'.blocks.length < f.blocks.length do fail s!"{f.name}: no block removed"
  -- mutants of the object after the step
  let some f₀ := h₃.runtime.module.func? "__C_recv_0_1" | fail "no __C_recv_0_1"
  let some f₀' := m.memCfgCleanup.runtime.find? (·.name == "__C_recv_0_1") | fail "no __C_recv_0_1"
  let hOf (f : HFunc) : H.Object := ⟨h₃.init, replaceFunc h₃.runtime "__C_recv_0_1" f⟩
  let refused (what det : String) (f : HFunc) : IO Unit := do
    if Mem.checkMemCfgCleanup (hOf f) m.memCfgCleanup then fail s!"{what}: accepted"
    unless Mem.whyMemCfgCleanup (hOf f) m.memCfgCleanup == some ("runtime", s!"__C_recv_0_1: {det}") do
      fail s!"{what}: {repr (Mem.whyMemCfgCleanup (hOf f) m.memCfgCleanup)}"
  -- the `phi` of `block2` takes `0.i256` from `block9`, which enters `block2` through the removed `block17`
  let phiOp (g : Phi → Phi) (b : HBlock) : Option HBlock :=
    if b.id == 2 then some { b with phis := b.phis.map g } else none
  let some fa := editBlock f₀ (phiOp fun p => { p with incoming := p.incoming.map fun (o, q) =>
    if q == 9 then (.var 12345, q) else (o, q) }) | fail "no phi to edit"
  refused "the phi's operand from block9 changed" "phi operands differ on an edge (block2 from block9 (block17 in the input))" fa
  let some fb := editBlock f₀ (phiOp fun p => { p with incoming := p.incoming.map fun (o, q) =>
    if q == 9 then (o, 17) else (o, q) }) | fail "no phi to edit"
  refused "the phi's incoming block not renamed" "phi operands differ on an edge (block2 from block9 (block17 in the input))" fb
  let some fc := editBlock f₀ fun b => if b.id == 9 then some { b with body := b.body.tail } else none
    | fail "no body to edit"
  refused "a statement of a kept block dropped" "statements differ (block9)" fc
  -- a block the input lacks, and a function whose entry changed
  let fd := { f₀ with blocks := f₀.blocks ++ [{ f₀.blocks.head! with id := 99 }] }
  refused "a block the input lacks" "block not in the input (block99)" fd
  -- the output itself, and a function equal to the input's, are accepted
  unless Mem.checkMemCfgCleanup (hOf f₀) m.memCfgCleanup do fail "the output: rejected"
  unless Mem.checkMemCfgCleanup (hOf f₀') m.memCfgCleanup do fail "the input as its own output: rejected"

/-! ## Mutants of FeConstant's composite step

The record lists the functions as `legalize_edge_split` left them (aggregates), the object `h₀` has
the functions as `mem_cleanup` left them (scalars).  Each mutant edits one function of `h₀`'s
runtime section, or one of the record's, and `Mem.check` refuses it at `mem_legalize` with the
reason `MemLeg.whyFunc` gives (`Mem.why`).  The functions: `impl_AbiFrame__len` has one `agg.make`
of two fields (`layout_4`) and a load of the second; `encode_return_alloc` has two `agg.make`s of
three fields (`layout_5`) in two blocks, so two slots. -/

/-- `f`'s block bodies, each statement edited by `g`. -/
def mapStmts (f : HFunc) (g : HStmt → HStmt) : HFunc :=
  { f with blocks := f.blocks.map fun b => { b with body := b.body.map g } }

def isStore (s : HStmt) : Bool := match s.inst with | .base (.mstore ..) => true | _ => false

/-- The body with its `n`-th `mstore` removed. -/
def dropStore (n : Nat) (body : List HStmt) : Option (List HStmt) :=
  ((body.zipIdx.filter fun (s, _) => isStore s)[n]?).map fun (_, i) => body.eraseIdx i

/-- The body with the stored values of its first two `mstore`s exchanged. -/
def swapStoreValues (body : List HStmt) : Option (List HStmt) :=
  match body.filter isStore with
  | s₁ :: s₂ :: _ =>
    match s₁.inst, s₂.inst with
    | .base (.mstore a₁ v₁ t₁), .base (.mstore a₂ v₂ t₂) =>
      if v₁ == v₂ then none
      else some (body.map fun s =>
        if s == s₁ then { s with inst := .base (.mstore a₁ v₂ t₁) }
        else if s == s₂ then { s with inst := .base (.mstore a₂ v₁ t₂) } else s)
    | _, _ => none
  | _ => none

/-- The body with the `gep` before its first `mload` pointing at the other of fields 0 and 1. -/
def wrongLoadField : List HStmt → Option (List HStmt)
  | s₁ :: s₂ :: rest =>
    match s₁.inst, s₂.inst with
    | .gep T b [i, .imm n j], .base (.mload _ _) =>
      some ({ s₁ with inst := .gep T b [i, .imm n (if j == 0 then 1 else 0)] } :: s₂ :: rest)
    | _, _ => (wrongLoadField (s₂ :: rest)).map (s₁ :: ·)
  | _ => none

/-- The body with its first two-field `agg.make` operands exchanged. -/
def swapMakeArgs : List HStmt → Option (List HStmt)
  | s :: rest =>
    match s.inst with
    | .aggMake T [a, b] => some ({ s with inst := .aggMake T [b, a] } :: rest)
    | _ => (swapMakeArgs rest).map (s :: ·)
  | [] => none

/-- The `gep`s through the slot `src` go through `dst`. -/
def shareSlot (src dst : Nat) (s : HStmt) : HStmt :=
  match s.inst with
  | .gep T (.var x) idxs => if x == src then { s with inst := .gep T (.var dst) idxs } else s
  | _ => s

#eval show IO Unit from do
  let (_, m, r, h, _) ← load "FeConstant"
  let h₀ := r.before h
  let inBody (g : List HStmt → Option (List HStmt)) (f : HFunc) : Option HFunc :=
    editBlock f fun b => (g b.body).map fun body => { b with body }
  -- the function of the output edited
  let outMutants : List (String × String × (HFunc → Option HFunc) × String) :=
    [("a field store dropped (the second)", "impl_AbiFrame__len", inBody (dropStore 1),
        "terminator differs"),
     ("a field store dropped (the first)", "impl_AbiFrame__len", inBody (dropStore 0),
        "terminator differs"),
     ("two fields' stored values exchanged", "impl_AbiFrame__len", inBody swapStoreValues,
        "the stores of an agg.make differ"),
     ("the load of an extract_value from the wrong field", "impl_AbiFrame__len",
        inBody wrongLoadField, "an extract_value window differs"),
     ("a slot shared by two agg.makes", "encode_return_alloc",
        fun f => some (mapStmts f (shareSlot 23 36)), "two aggregates share a slot"),
     ("the slot not allocated", "impl_AbiFrame__len", inBody fun body => if body.isEmpty then none else some body.tail,
        "terminator differs")]
  for (what, n, e, reason) in outMutants do
    let some f₂ := h₀.runtime.module.func? n >>= e | fail s!"{what}: no place for the edit"
    let h₂ : H.Object := ⟨h₀.init, replaceFunc h₀.runtime n f₂⟩
    if Mem.check m h₂ then fail s!"{what}: accepted"
    unless Mem.why m h₂ == some ("mem_legalize", "runtime", s!"{n}: {reason}") do
      fail s!"{what}: Mem.why {repr (Mem.why m h₂)}"
  -- the function of the record edited: its `agg.make` operands exchanged, the output unchanged
  let mi : Mem.Rec := { m with memLegalize := { m.memLegalize with runtime := m.memLegalize.runtime.map fun f =>
    if f.name == "impl_AbiFrame__len" then (inBody swapMakeArgs f).getD f else f } }
  if decide (mi = m) then fail "the record's operands exchanged: no place for the edit"
  if Mem.check mi h₀ then fail "the record's operands exchanged: accepted"
  unless Mem.why mi h₀ == some ("mem_legalize", "runtime", "impl_AbiFrame__len: the stores of an agg.make differ") do
    fail s!"the record's operands exchanged: Mem.why {repr (Mem.why mi h₀)}"
  -- a function the object lacks
  let mg : Mem.Rec := { m with memLegalize := { m.memLegalize with runtime :=
    { m.memLegalize.runtime.head! with name := "ghost" } :: m.memLegalize.runtime } }
  if Mem.check mg h₀ then fail "a step that lists a function the object lacks: accepted"
  unless Mem.why mg h₀ == some ("mem_legalize", "runtime", "ghost: not in the object after the pass") do
    fail s!"a ghost function: Mem.why {repr (Mem.why mg h₀)}"

/-! ## `Mem.Rec.before`: the steps are undone last first -/

#eval show IO Unit from do
  let (_, _, r, h, _) ← load "FeConstant"
  let h₀ := r.before h
  let f := h₀.runtime.module.funcs.head!
  -- three versions of one function, one for each step to put back
  let v (k : Nat) : HFunc := { f with rets := (List.replicate k Ty.unit) ++ f.rets }
  let some (g : HFunc) := h₀.runtime.module.funcs.find? (·.name != f.name) | fail "FeConstant: one function"
  let at_ (m : Mem.Rec) (x : HFunc) : Option HFunc := (m.before h₀).runtime.module.func? x.name
  -- the object before the legalization has each function as the first step that lists it had it: the
  -- composite step puts back the version before it, and `legalize_edge_split`, which ran before,
  -- puts back the version before that
  let m₃ : Mem.Rec := ⟨⟨[], [v 1]⟩, ⟨[], [v 2]⟩, ⟨[], [v 3]⟩, rawAt ⟨[], [v 4]⟩⟩
  unless at_ m₃ f == some (v 1) do fail "Mem.Rec.before: the function three steps list"
  unless at_ { m₃ with legalizeEdgeSplit := ⟨[], []⟩ } f == some (v 2) do
    fail "Mem.Rec.before: the function the composite step and raw_memory_cleanup list"
  unless at_ { m₃ with legalizeEdgeSplit := ⟨[], []⟩, memLegalize := ⟨[], []⟩ } f == some (v 3) do
    fail "Mem.Rec.before: the function raw_memory_cleanup lists"
  unless at_ { m₃ with memLegalize := ⟨[], []⟩ } f == some (v 1) do
    fail "Mem.Rec.before: the function legalize_edge_split and raw_memory_cleanup list"
  -- the constructor section's functions are put back there only
  let mi : Mem.Rec := ⟨⟨[], []⟩, ⟨[{ (h₀.init.module.funcs.head!) with rets := [.unit] }], []⟩, ⟨[], []⟩, Group.empty Group.rawPasses⟩
  unless (mi.before h₀).init.module.funcs.head? == some { (h₀.init.module.funcs.head!) with rets := [.unit] } &&
      (mi.before h₀).runtime == h₀.runtime do
    fail "Mem.Rec.before: a function of the constructor section"
  -- the other functions are left as they were, in their place
  unless (m₃.before h₀).runtime.module.funcs.map (·.name) == h₀.runtime.module.funcs.map (·.name) &&
      at_ m₃ g == some g do
    fail "Mem.Rec.before: the other functions"

/-! ## `legalize_edge_split`: the split of the critical edges of a function with an aggregate `phi`

`Mem.checkLegalizeEdgeSplit h c` is `S13.checkUpdate`: each function the step lists, as it was before
the pass, against the function of its name in the object `h` after it.  The input has an aggregate
`phi` (`v12.@__enum_lowered_layout_5_6 = phi …`) and aggregate values (`agg.make`, `extract_value`),
which the last edge split of the pipeline never had; the check compares them as it compares any
operand, type and statement.  The pair is the real one: `downcast` of
`top265-O0/typed_call_returns/Response` at corpus v16, the text `lowered` has and the output of
`legalize_edge_split` (four of its critical edges split, `block24` to `block27`, as the compiler splits
every critical edge of a function with an aggregate `phi`, whether or not it enters one). -/

def downcastPre : String := "
func private %downcast(v0.i256) -> (i1, i256) {
    block0:
        v2.i256 = call %to_word v0;
        br 0.i1 block2 block3;

    block2:
        v68.i256 = sub 0.i256 1.i256;
        v69.i1 = lt 0.i256 1.i256;
        br v69 block22 block23;

    block3:
        br 0.i1 block18 block16;

    block4:
        v12.@__enum_lowered_layout_5_6 = phi (v55 block5) (v57 block9) (v59 block12) (v60 block13) (v62 block15) (v64 block19) (v65 block20);
        v70.i256 = extract_value v12 0.i256;
        v71.i1 = bitcast v70 i1;
        v67.i256 = extract_value v12 1.i256;
        return (v71, v67);

    block5:
        v73.i256 = bitcast 0.i1 i256;
        v55.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v73 0.i256;
        jump block4;

    block6:
        v17.i1 = slt v2 0.i256;
        br v17 block9 block10;

    block8:
        v21.i256 = and v2 -57896044618658097711785492504343953926634992332820282019728792003956564819968.i256;
        v22.i1 = eq v21 0.i256;
        v23.i1 = is_zero v22;
        br v23 block5 block6;

    block9:
        v75.i256 = bitcast 0.i1 i256;
        v57.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v75 0.i256;
        jump block4;

    block10:
        v28.i1 = slt v68 v2;
        br v28 block12 block13;

    block12:
        v77.i256 = bitcast 0.i1 i256;
        v59.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v77 0.i256;
        jump block4;

    block13:
        v33.i256 = call %impl_trait_usize__from_word v2;
        v78.i256 = bitcast 1.i1 i256;
        v60.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v78 v33;
        jump block4;

    block15:
        v80.i256 = bitcast 0.i1 i256;
        v62.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v80 0.i256;
        jump block4;

    block16:
        v39.i1 = gt v2 -1.i256;
        br v39 block19 block20;

    block18:
        v42.i256 = and v2 -57896044618658097711785492504343953926634992332820282019728792003956564819968.i256;
        v43.i1 = eq v42 0.i256;
        v44.i1 = is_zero v43;
        br v44 block15 block16;

    block19:
        v82.i256 = bitcast 0.i1 i256;
        v64.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v82 0.i256;
        jump block4;

    block20:
        v48.i256 = call %impl_trait_usize__from_word v2;
        v83.i256 = bitcast 1.i1 i256;
        v65.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v83 v48;
        jump block4;

    block22:
        evm_revert_word 1313373041.i256 17.i256;

    block23:
        br 1.i1 block8 block6;
}
"

def downcastPost : String := "
func private %downcast(v0.i256) -> (i1, i256) {
    block0:
        v2.i256 = call %to_word v0;
        br 0.i1 block2 block3;

    block2:
        v68.i256 = sub 0.i256 1.i256;
        v69.i1 = lt 0.i256 1.i256;
        br v69 block22 block23;

    block3:
        br 0.i1 block18 block24;

    block4:
        v12.@__enum_lowered_layout_5_6 = phi (v55 block5) (v57 block9) (v59 block12) (v60 block13) (v62 block15) (v64 block19) (v65 block20);
        v70.i256 = extract_value v12 0.i256;
        v71.i1 = bitcast v70 i1;
        v67.i256 = extract_value v12 1.i256;
        return (v71, v67);

    block5:
        v73.i256 = bitcast 0.i1 i256;
        v55.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v73 0.i256;
        jump block4;

    block25:
        jump block6;

    block27:
        jump block6;

    block6:
        v17.i1 = slt v2 0.i256;
        br v17 block9 block10;

    block8:
        v21.i256 = and v2 -57896044618658097711785492504343953926634992332820282019728792003956564819968.i256;
        v22.i1 = eq v21 0.i256;
        v23.i1 = is_zero v22;
        br v23 block5 block25;

    block9:
        v75.i256 = bitcast 0.i1 i256;
        v57.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v75 0.i256;
        jump block4;

    block10:
        v28.i1 = slt v68 v2;
        br v28 block12 block13;

    block12:
        v77.i256 = bitcast 0.i1 i256;
        v59.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v77 0.i256;
        jump block4;

    block13:
        v33.i256 = call %impl_trait_usize__from_word v2;
        v78.i256 = bitcast 1.i1 i256;
        v60.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v78 v33;
        jump block4;

    block15:
        v80.i256 = bitcast 0.i1 i256;
        v62.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v80 0.i256;
        jump block4;

    block24:
        jump block16;

    block26:
        jump block16;

    block16:
        v39.i1 = gt v2 -1.i256;
        br v39 block19 block20;

    block18:
        v42.i256 = and v2 -57896044618658097711785492504343953926634992332820282019728792003956564819968.i256;
        v43.i1 = eq v42 0.i256;
        v44.i1 = is_zero v43;
        br v44 block15 block26;

    block19:
        v82.i256 = bitcast 0.i1 i256;
        v64.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v82 0.i256;
        jump block4;

    block20:
        v48.i256 = call %impl_trait_usize__from_word v2;
        v83.i256 = bitcast 1.i1 i256;
        v65.@__enum_lowered_layout_5_6 = agg.make @__enum_lowered_layout_5_6 v83 v48;
        jump block4;

    block22:
        evm_revert_word 1313373041.i256 17.i256;

    block23:
        br 1.i1 block8 block27;
}
"

def enumTypes : String := "type @__enum_lowered_layout_5_6 = {i256, i256};\n"

/-- The step's record, `f` listed in both sections, and the object after it. -/
def splitPair (preText postText : String) : Pre.Changed × H.Object :=
  let (h, h') := pair (enumTypes ++ preText) (enumTypes ++ postText)
  (⟨h.init.module.funcs, h.runtime.module.funcs⟩, h')

def splitRec (c : Pre.Changed) : Mem.Rec := ⟨c, ⟨[], []⟩, ⟨[], []⟩, Group.empty Group.rawPasses⟩

/-- `Mem.checkLegalizeEdgeSplit` accepts, `Mem.why` agrees, and `c.before h'` is the object before. -/
def splitAccepts (what preText postText : String) : IO Unit := do
  let (c, h') := splitPair preText postText
  unless Mem.checkLegalizeEdgeSplit h' c do fail s!"{what}: rejected: {repr (Mem.why (splitRec c) h')}"
  unless (Mem.why (splitRec c) h').isNone && Mem.check (splitRec c) h' do
    fail s!"{what}: accepted, but Mem.why/Mem.check give {repr (Mem.why (splitRec c) h')}"
  unless decide (c.before h' = (pair (enumTypes ++ preText) (enumTypes ++ postText)).1) do
    fail s!"{what}: the object before the pass is not the input"

/-- It is rejected at `legalize_edge_split`, in both sections, for the reason `r` of `S13.whyFunc`. -/
def splitRejects (what cat detail preText postText : String) : IO Unit := do
  let (c, h') := splitPair preText postText
  if Mem.checkLegalizeEdgeSplit h' c || Mem.check (splitRec c) h' then fail s!"{what}: accepted"
  let name := (c.init.head?.map (·.name)).getD ""
  unless Mem.why (splitRec c) h' == some ("legalize_edge_split", "init", s!"{name}: {cat} ({detail})") do
    fail s!"{what}: Mem.why {repr (Mem.why (splitRec c) h')}"

#eval show IO Unit from do
  -- the real split: accepted
  splitAccepts "downcast" downcastPre downcastPost
  -- nothing split: the same function
  splitAccepts "downcast, unsplit" downcastPre downcastPre
  -- a step that lists nothing is accepted without reading the object
  unless Mem.checkLegalizeEdgeSplit (pair downcastPost downcastPost).2 ⟨[], []⟩ do fail "an empty step"
  -- mutants of the output
  splitRejects "a split block jumps elsewhere" "terminator differs" "block8" downcastPre
    (downcastPost.replace "block25:\n        jump block6;" "block25:\n        jump block16;")
  splitRejects "a split block holds a statement" "new block has phis or statements" "block25" downcastPre
    (downcastPost.replace "block25:\n        jump block6;"
      "block25:\n        v200.i256 = add v2 1.i256;\n        jump block6;")
  splitRejects "a split block has two predecessors" "new block has no one input predecessor" "block25" downcastPre
    (downcastPost.replace "br 1.i1 block8 block27;" "br 1.i1 block8 block25;")
  splitRejects "a stray block" "new block has no one input predecessor" "block28" downcastPre
    (downcastPost.replace "block22:\n        evm_revert_word" "block28:\n        jump block6;\n\n    block22:\n        evm_revert_word")
  splitRejects "the aggregate phi's operand changed" "phis differ" "block4" downcastPre
    (downcastPost.replace "(v55 block5) (v57 block9)" "(v57 block5) (v57 block9)")
  splitRejects "the aggregate phi's operands exchanged" "phis differ" "block4" downcastPre
    (downcastPost.replace "(v55 block5) (v57 block9)" "(v57 block5) (v55 block9)")
  splitRejects "the aggregate phi's type changed" "phis differ" "block4" downcastPre
    (downcastPost.replace "v12.@__enum_lowered_layout_5_6 = phi" "v12.i256 = phi")
  splitRejects "an aggregate statement changed" "statements differ" "block13" downcastPre
    (downcastPost.replace "agg.make @__enum_lowered_layout_5_6 v78 v33" "agg.make @__enum_lowered_layout_5_6 v33 v78")
  splitRejects "a call changed" "statements differ" "block13" downcastPre
    (downcastPost.replace "call %impl_trait_usize__from_word v2" "call %impl_trait_usize__from_word v0")
  splitRejects "a branch slot retargeted to an input block" "new block has no one input predecessor" "block24"
    downcastPre
    (downcastPost.replace "br 0.i1 block18 block24;" "br 0.i1 block18 block6;")
  splitRejects "the entry's statements changed" "statements differ" "block0" downcastPre
    (downcastPost.replace "call %to_word v0" "call %to_word v2")
  splitRejects "the return changed" "terminator differs" "block4" downcastPre
    (downcastPost.replace "return (v71, v67)" "return (v67, v71)")
  -- mutants of the input (the record's side)
  splitRejects "the input's branch slot changed" "terminator differs" "block3"
    (downcastPre.replace "br 0.i1 block18 block16;" "br 0.i1 block16 block16;") downcastPost
  splitRejects "the input's phi operand changed" "phis differ" "block4"
    (downcastPre.replace "(v60 block13)" "(v33 block13)") downcastPost
  splitRejects "the input's statement changed" "statements differ" "block0"
    (downcastPre.replace "call %to_word v0" "call %to_word v7") downcastPost
  -- the function the step lists is not in the object after it
  let (c, h') := splitPair downcastPre downcastPost
  let ghost : Pre.Changed := ⟨c.init.map ({ · with name := "ghost" }), c.runtime.map ({ · with name := "ghost" })⟩
  if Mem.checkLegalizeEdgeSplit h' ghost then fail "a step that lists a function the object lacks: accepted"
  unless Mem.why (splitRec ghost) h' ==
      some ("legalize_edge_split", "init", "ghost: not in the object after the pass") do
    fail s!"a ghost function: Mem.why {repr (Mem.why (splitRec ghost) h')}"
  -- a step that lists the function in the runtime section only is checked there
  unless Mem.why (splitRec ⟨[], c.runtime⟩) h' == none do fail "a step in the runtime section only: accepted"
  let (cm, hm) := splitPair downcastPre (downcastPost.replace "br v69 block22 block23" "br v69 block22 block22")
  unless Mem.why (splitRec ⟨[], cm.runtime⟩) hm ==
      some ("legalize_edge_split", "runtime", "downcast: terminator differs (block2)") do
    fail s!"a step in the runtime section only: {repr (Mem.why (splitRec ⟨[], cm.runtime⟩) hm)}"

/-! Response's own record at `-O0` (`S13Tests/Response.O0.sidecar.json`, `typed_call_returns/Response`):
    `legalize_edge_split` lists `downcast` of the runtime section and nothing else, with the pair above.
    The step is accepted, and the whole record is, now that `mem_legalize` reads `downcast`'s
    aggregate `phi` (tier 3). -/
#eval show IO Unit from do
  let (_, m, r, h, _) ← load "Response"
  let h₀ := r.before h
  let h₃ := Group.before m.rawMemoryCleanup h₀
  let h₂ := m.memCfgCleanup.before h₃
  let h₁ := m.memLegalize.before h₂
  unless m.legalizeEdgeSplit.init.isEmpty && m.legalizeEdgeSplit.runtime.map (·.name) == ["downcast"] do
    fail "Response: the step lists another function"
  unless Group.allEmpty m.rawMemoryCleanup do fail "Response: the raw cleanup lists a function"
  -- the text above is the record's
  let (c, _) := splitPair downcastPre downcastPost
  unless c.runtime == m.legalizeEdgeSplit.runtime do fail "Response: the text is not the record's function"
  unless Mem.checkLegalizeEdgeSplit h₁ m.legalizeEdgeSplit do
    fail s!"Response: legalize_edge_split rejected: {repr (Mem.why m h₀)}"
  unless (Mem.whyLegalizeEdgeSplit h₁ m.legalizeEdgeSplit).isNone do fail "Response: why disagrees"
  unless Mem.check m h₀ do fail "Response: Mem.check refuses"
  unless (Mem.why m h₀).isNone do fail "Response: why disagrees"
  -- the step alone, on an object whose `downcast` is not the split: refused
  let h₃ : H.Object := ⟨h₁.init, replaceFunc h₁.runtime "downcast" (m.legalizeEdgeSplit.runtime.head!)⟩
  unless Mem.checkLegalizeEdgeSplit h₃ m.legalizeEdgeSplit do fail "Response: the function unsplit is refused"
  let some f' := h₁.runtime.module.func? "downcast" | fail "Response: no downcast"
  let f₂ := { f' with blocks := f'.blocks.filter (·.id != 24) }
  if Mem.checkLegalizeEdgeSplit ⟨h₁.init, replaceFunc h₁.runtime "downcast" f₂⟩ m.legalizeEdgeSplit then
    fail "Response: a split block removed but its predecessor's slot kept: accepted"

end Fe.Sonatina.Stage3.Place.S13.Tests
