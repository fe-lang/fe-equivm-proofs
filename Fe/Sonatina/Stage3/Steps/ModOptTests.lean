import Fe.Sonatina.Stage3.Steps.ModOpt
import Fe.Sonatina.H.Parse

/-!
# Tests of the module optimizer's checker (`s4/modsteps`)

`ModOpt.check U M mo` on hand-built records between hand-written modules (both entries `main`, empty symbol tables), with
`ModOpt.why` agreeing on each verdict (`none` exactly when accepted).

- Accepted: the empty record between equal modules, and a record whose passes changed nothing (the names `fold_fresh`,
  `jump_thread` have no checker); a `cfg_cleanup` pass (`Merge`) among passes that changed nothing; two `cfg_cleanup` passes
  that merge one block each, in the order they ran; a `dead_func_elim` pass (`Prune`) that drops a function; a
  `dead_arg_elim` pass (`SigOpt`) that drops a parameter with its arguments.
- Refused, with the pass and the reason: an unknown kind (`jump_thread`) that changed a function; a `cfg_cleanup` pass whose
  step has a kind with no checker; a step its checker refuses; an unread pass; the two `cfg_cleanup` passes in the wrong
  order; `dead_func_elim` dropping a function the output still has; `dead_arg_elim` whose output still reads the dropped
  parameter.
- Refused because the replay does not reach `M` (the object before the first pass is not a selection of `U`): the empty
  record between different modules; a record whose step lists a function that is not `U`'s; `M` with a function the record
  does not list; a step that lists the function in the runtime section only; entries that differ.  A function `U` has and
  `M` lacks needs no record: `M` is then a selection of `U` (accepted).
-/

namespace Fe.Sonatina.Stage3.Place.ModOpt.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.Group

def modOf (text : String) : HModule :=
  match H.Parse.parseSnapshot text [] with
  | .ok m => m
  | .error e => panic! e

/-- The handover module of a text, both entries `main`. -/
def hov (text : String) (entry : String := "main") : Select.Handover := ⟨modOf text, entry, entry⟩

/-- The functions of `text` named in `names`, as they stand there. -/
def funcsOf (text : String) (names : List String) : List HFunc :=
  (modOf text).funcs.filter fun f => names.contains f.name

/-- A pass `name` with one step of the kind `kind` that lists the functions `names` of `pre` in both sections, and drops the
    functions `dropped` of `pre`. -/
def passOf (name kind pre : String) (names : List String) (dropped : List String := []) : Pass :=
  let fs := funcsOf pre names
  let ds := funcsOf pre dropped
  ⟨name, .step ⟨if fs.isEmpty then [] else [⟨kind, ⟨fs, fs⟩, {}⟩], ⟨ds, ds⟩, ⟨[], []⟩⟩⟩

/-- A pass that changed nothing. -/
def emptyPass (name : String) : Pass := ⟨name, .step ⟨[], ⟨[], []⟩, ⟨[], []⟩⟩⟩

def run (U M : Select.Handover) (mo : Rec) : Bool × Option (Nat × String × String × String) :=
  (check U M mo [] [], why U M mo [] [])

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def expect (what : String) (b : Bool) : IO Unit := unless b do throw (IO.userError what)

def accepted (what : String) (U M : Select.Handover) (mo : Rec) : IO Unit :=
  match run U M mo with
  | (true, none) => pure ()
  | r => throw (IO.userError s!"{what}: expected accepted, got {repr r}")

/-- Refused, by the pass `i` named `name`, in the section `sec` (any if `*`), with a reason that contains `sub`. -/
def refused (what : String) (U M : Select.Handover) (mo : Rec) (i : Nat) (name sec sub : String) : IO Unit :=
  match run U M mo with
  | (false, some (i', name', sec', r)) =>
    expect s!"{what}: the pass {i'} {name'} in {sec'}: {r}" (i' == i && name' == name && (sec == "*" || sec' == sec) && has r sub)
  | r => throw (IO.userError s!"{what}: expected refused, got {repr r}")

def sub (text a b : String) : String :=
  if has text a then text.replace a b else panic! s!"no `{a}` in the text"

def mainF : String := "
func private %main() {
    block0:
        v0.i256 = call %f 3.i256;
        return;
}
"

/-- `f` in three blocks, two jumps. -/
def u1 : String := mainF ++ "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        jump block1;

    block1:
        v2.i256 = mul v1 v1;
        jump block2;

    block2:
        v3.i256 = sub v2 v0;
        return v3;
}
"

/-- `f` with its first jump merged. -/
def mid1 : String := mainF ++ "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i256 = mul v1 v1;
        jump block2;

    block2:
        v3.i256 = sub v2 v0;
        return v3;
}
"

/-- `f` in one block. -/
def m1 : String := mainF ++ "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i256 = mul v1 v1;
        v3.i256 = sub v2 v0;
        return v3;
}
"

def deadF : String := "
func private %dead() {
    block0:
        return;
}
"

/-! ## Accepted -/

#eval show IO Unit from do
  accepted "the empty record" (hov u1) (hov u1) []
  accepted "passes that changed nothing" (hov u1) (hov u1)
    [emptyPass "fold_fresh", emptyPass "jump_thread", emptyPass "cfg_cleanup", emptyPass "dead_func_elim"]
  accepted "a step that lists no function, of a kind with no checker" (hov u1) (hov u1)
    [⟨"jump_thread", .step ⟨[⟨"jump_thread", ⟨[], []⟩, {}⟩], ⟨[], []⟩, ⟨[], []⟩⟩⟩]
  accepted "cfg_cleanup" (hov u1) (hov m1)
    [emptyPass "fold_fresh", passOf "cfg_cleanup" "cfg_cleanup" u1 ["f"], emptyPass "jump_thread"]
  accepted "two cfg_cleanup passes" (hov u1) (hov m1)
    [passOf "cfg_cleanup" "cfg_cleanup" u1 ["f"], emptyPass "jump_thread", passOf "cfg_cleanup" "cfg_cleanup" mid1 ["f"]]
  accepted "dead_func_elim" (hov (u1 ++ deadF)) (hov u1) [passOf "dead_func_elim" "" (u1 ++ deadF) [] ["dead"]]
  -- `M` a selection of `U`'s functions: the dropped function need not be recorded (`Select.check`)
  accepted "a dropped function the record omits" (hov (u1 ++ deadF)) (hov u1) []
  accepted "dead_func_elim, then cfg_cleanup" (hov (u1 ++ deadF)) (hov m1)
    [passOf "dead_func_elim" "" (u1 ++ deadF) [] ["dead"], passOf "cfg_cleanup" "cfg_cleanup" u1 ["f"]]

/-! ## Refused by a pass -/

#eval show IO Unit from do
  refused "an unknown kind that changed a function" (hov u1) (hov m1)
    [emptyPass "fold_fresh", passOf "jump_thread" "jump_thread" u1 ["f"]] 1 "jump_thread" "" "no checker for the pass jump_thread"
  refused "a step kind with no checker" (hov u1) (hov m1) [passOf "cfg_cleanup" "jump_thread" u1 ["f"]] 0 "cfg_cleanup" "init"
    "no checker for the step kind jump_thread"
  refused "a step its checker refuses" (hov u1) (hov (sub m1 "sub v2 v0" "sub v2 v1"))
    [passOf "cfg_cleanup" "cfg_cleanup" u1 ["f"]] 0 "cfg_cleanup" "init" "f: "
  refused "an unread pass" (hov u1) (hov m1) [⟨"cfg_cleanup", .unread "adds the function g"⟩] 0 "cfg_cleanup" ""
    "adds the function g"
  refused "two cfg_cleanup passes in the wrong order" (hov u1) (hov m1)
    [passOf "cfg_cleanup" "cfg_cleanup" mid1 ["f"], passOf "cfg_cleanup" "cfg_cleanup" u1 ["f"]] 0 "cfg_cleanup" "init" "f: "
  refused "dead_func_elim of a function the output has" (hov (u1 ++ deadF)) (hov (u1 ++ deadF))
    [passOf "dead_func_elim" "" (u1 ++ deadF) [] ["dead"]] 0 "dead_func_elim" "init" "dead: still in the object"

/-! ## `dead_arg_elim` -/

def deadPre : String := "
func private %main() {
    block0:
        v0.i256 = call %caller 3.i256;
        return;
}

func private %caller(v0.i256) -> i256 {
    block0:
        v2.i256 = add v0 5.i256;
        v1.i256 = call %callee v0 v2;
        return v1;
}

func private %callee(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = add v0 1.i256;
        return v2;
}
"

def deadPost : String := sub (sub deadPre "call %callee v0 v2" "call %callee v0") "%callee(v0.i256, v1.i256)" "%callee(v0.i256)"

#eval show IO Unit from do
  accepted "dead_arg_elim" (hov deadPre) (hov deadPost) [passOf "dead_arg_elim" "dead_arg_elim" deadPre ["caller", "callee"]]
  refused "dead_arg_elim: the output reads the dropped parameter" (hov deadPre) (hov (sub deadPost "add v0 1.i256" "add v0 v1"))
    [passOf "dead_arg_elim" "dead_arg_elim" deadPre ["caller", "callee"]] 0 "dead_arg_elim" "*" "dead_arg_elim: "
  refused "dead_arg_elim: a caller the step does not list" (hov deadPre) (hov deadPost)
    [passOf "dead_arg_elim" "dead_arg_elim" deadPre ["callee"]] 0 "dead_arg_elim" "*" "dead_arg_elim: "

/-! ## Refused: the replay does not reach `M` -/

#eval show IO Unit from do
  refused "the empty record between different modules" (hov u1) (hov m1) [] 0 "select" "init" "f: not the function"
  refused "passes that changed nothing between different modules" (hov u1) (hov m1) [emptyPass "fold_fresh"] 1 "select" "init"
    "f: not the function"
  refused "a step that lists a function U does not have" (hov (sub u1 "add v0 1.i256" "add v0 2.i256")) (hov m1)
    [passOf "cfg_cleanup" "cfg_cleanup" u1 ["f"]] 1 "select" "init" "f: not the function"
  refused "M changed a function the record does not list" (hov u1) (hov (sub m1 "call %f 3.i256" "call %f 4.i256"))
    [passOf "cfg_cleanup" "cfg_cleanup" u1 ["f"]] 1 "select" "init" "main: not the function"
  refused "a step that lists the function in the runtime section only" (hov u1) (hov m1)
    [⟨"cfg_cleanup", .step ⟨[⟨"cfg_cleanup", ⟨[], funcsOf u1 ["f"]⟩, {}⟩], ⟨[], []⟩, ⟨[], []⟩⟩⟩] 1 "select" "init"
    "f: not the function"
  refused "entries that differ" (hov u1 "other") (hov u1) [] 0 "" "init" "the entries differ"

end Fe.Sonatina.Stage3.Place.ModOpt.Tests
