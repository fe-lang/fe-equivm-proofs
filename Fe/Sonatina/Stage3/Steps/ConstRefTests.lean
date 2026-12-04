import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of the check of `constref_specialize` (`Stage3/Steps/ConstRef.lean`, `s3/constref`)

`ConstRef.secCheck` on hand-written sections in the IR text syntax: the section after the pass (the clones, the callers rewritten),
the clones the pass added and the callers as they were; and the first pass of the constref group (`Group.constrefPasses`).

Accepted: a clone of a function that reads its `constref` parameter (through `const.index` and `const.load`), the caller calling it
with a static `const.ref $a` argument; two clones of one function for two globals, called from two sites; a caller in two blocks
(the reference in the entry block, the call below); two callers; a clone nobody calls; a call that passes another reference the
caller keeps calling the original; the pass with no clone and a caller that is unchanged.

Rejected, each with the reason `whySec` names:
* a clone specialised to another global than the argument the caller passes (the caller's texts then are not the rewrite);
* a call rewritten though the argument is another reference, or is not static (a variable also defined by a phi);
* a clone that differs from the original elsewhere (an operation, a use of the parameter left, a result type);
* a caller left calling the original at a static call, or calling another function than the clone;
* a clone of an original the section lacks, at a parameter the original lacks, or named as another function;
* a function that is not a caller of the step and calls a clone, a clone as the entry, a clone with an id the original uses.
-/

namespace Fe.Sonatina.Stage3.Place.ConstRef.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests

def types : List String :=
  ["global private const [i64; 3] $a = [10, 20, 30];", "global private const [i64; 3] $b = [1, 2, 3];"]

def secOf (fns : List String) : HSection :=
  match H.Parse.parseModule (hdr types ++ "\n".intercalate fns) with
  | .ok m => ⟨m, "main", []⟩
  | .error e => panic! e

def fnOf (fn : String) : HFunc := (readFn types fn).2

/-- The text reads as a module with a function. -/
def reads (text : String) : Bool :=
  match H.Parse.parseModule (hdr types ++ text) with
  | .ok m => !m.funcs.isEmpty
  | .error _ => false

#guard !reads "func nonsense"

/-- The original `f`: reads the element 1 of its second parameter. -/
def f (rest : String := "") : String := "
func private %f(v0.i256, v1.constref<[i64; 3]>) -> i256 {
    block0:
        v2.constref<i64> = const.index v1 1.i256;
        v3.i64 = const.load v2;
        v4.i256 = zext v3 i256;
        v5.i256 = add v0 v4;
        @REST@
        return v5;
}
".replace "@REST@" rest

/-- The clone of `f` for the global `g` (`a` or `b`), named `name`, with `v` the id of its `const.ref`. -/
def clone (name g : String) (v : Nat := 9) (body : String := "
        v2.constref<i64> = const.index v@V@ 1.i256;
        v3.i64 = const.load v2;
        v4.i256 = zext v3 i256;
        v5.i256 = add v0 v4;") : String := "
func private %@NAME@(v0.i256, v1.constref<[i64; 3]>) -> i256 {
    block0:
        v@V@.constref<[i64; 3]> = const.ref $@G@;
@BODY@
        return v5;
}
".replace "@NAME@" name |>.replace "@G@" g |>.replace "@BODY@" (body.replace "@V@" (toString v)) |>.replace "@V@" (toString v)

def cloneA : String := clone "f__constref_a1_g0" "a"
def cloneB : String := clone "f__constref_a1_g1" "b"

/-- The caller `main` before the pass: `v0` is `const.ref $a` and the call passes it. -/
def mainBefore (call : String := "v6.i256 = call %f 7.i256 v0;") (g : String := "a") : String := "
func private %main() {
    block0:
        v0.constref<[i64; 3]> = const.ref $@G@;
        @CALL@
        evm_stop;
}
".replace "@G@" g |>.replace "@CALL@" call

def mainAfter : String := mainBefore "v6.i256 = call %f__constref_a1_g0 7.i256 v0;"

def cl : Clone.Fn := ⟨"f__constref_a1_g0", "f", 1⟩
def clB : Clone.Fn := ⟨"f__constref_a1_g1", "f", 1⟩

def obj (S : HSection) : H.Object := ⟨S, S⟩

/-- The section `fns` after the pass is accepted, with the clones `added` and the callers `before`. -/
def accepts (fns : List String) (added : List Clone.Fn) (before : List String) : Bool :=
  (fns.all reads && before.all reads && ConstRef.secCheck (secOf fns) added (before.map fnOf) &&
    (ConstRef.whySec (secOf fns) added (before.map fnOf)).isNone) ||
    dbgTrace s!"rejected: {repr (ConstRef.whySec (secOf fns) added (before.map fnOf))}" fun _ => false

/-- It is refused, with a reason that contains `r`. -/
def rejects (r : String) (fns : List String) (added : List Clone.Fn) (before : List String) : Bool :=
  let w := ConstRef.whySec (secOf fns) added (before.map fnOf)
  (fns.all reads && before.all reads && !ConstRef.secCheck (secOf fns) added (before.map fnOf) && w.any (has · r)) ||
    dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false

/-! ## Accepted -/

#guard accepts [mainAfter, f, cloneA] [cl] [mainBefore]
-- a clone nobody calls, and no caller listed
#guard accepts [mainBefore, f, cloneA] [cl] []
-- the pass that clones nothing: a caller that is unchanged
#guard accepts [mainBefore, f] [] [mainBefore]
#guard accepts [mainBefore, f] [] []
-- two clones of one function, for two globals, called at two sites
#guard accepts
  [ "
func private %main() {
    block0:
        v0.constref<[i64; 3]> = const.ref $a;
        v8.constref<[i64; 3]> = const.ref $b;
        v6.i256 = call %f__constref_a1_g0 7.i256 v0;
        v7.i256 = call %f__constref_a1_g1 v6 v8;
        evm_stop;
}", f, cloneA, cloneB] [cl, clB]
  [ "
func private %main() {
    block0:
        v0.constref<[i64; 3]> = const.ref $a;
        v8.constref<[i64; 3]> = const.ref $b;
        v6.i256 = call %f 7.i256 v0;
        v7.i256 = call %f v6 v8;
        evm_stop;
}"]
-- the reference in the entry block, the call in a block below it
#guard accepts
  [ "
func private %main() {
    block0:
        v0.constref<[i64; 3]> = const.ref $a;
        jump block1;
    block1:
        v6.i256 = call %f__constref_a1_g0 7.i256 v0;
        evm_stop;
}", f, cloneA] [cl]
  [ "
func private %main() {
    block0:
        v0.constref<[i64; 3]> = const.ref $a;
        jump block1;
    block1:
        v6.i256 = call %f 7.i256 v0;
        evm_stop;
}"]
-- a call whose argument is a parameter of the caller stays a call of the original
#guard accepts
  [ "
func private %g(v0.constref<[i64; 3]>) -> i256 {
    block0:
        v6.i256 = call %f 7.i256 v0;
        return v6;
}", f, cloneA] [cl]
  [ "
func private %g(v0.constref<[i64; 3]>) -> i256 {
    block0:
        v6.i256 = call %f 7.i256 v0;
        return v6;
}"]
-- two callers
#guard accepts
  [mainAfter, "
func private %g() -> i256 {
    block0:
        v0.constref<[i64; 3]> = const.ref $a;
        v6.i256 = call %f__constref_a1_g0 1.i256 v0;
        return v6;
}", f, cloneA] [cl]
  [mainBefore, "
func private %g() -> i256 {
    block0:
        v0.constref<[i64; 3]> = const.ref $a;
        v6.i256 = call %f 1.i256 v0;
        return v6;
}"]

/-! ## Rejected -/

-- a clone specialised to another global than the caller's argument
#guard rejects "not the caller as it was" [mainAfter, f, clone "f__constref_a1_g0" "b"] [cl] [mainBefore]
-- the call rewritten though the argument is another reference
#guard rejects "not the caller as it was" [mainBefore "v6.i256 = call %f__constref_a1_g0 7.i256 v0;" "b", f, cloneA] [cl]
  [mainBefore (g := "b")]
-- a clone that differs from the original: an operation, a use of the parameter left, the const.ref's id used by the original
#guard rejects "not the clone of f" [mainAfter, f, clone "f__constref_a1_g0" "a" (body := "
        v2.constref<i64> = const.index v@V@ 1.i256;
        v3.i64 = const.load v2;
        v4.i256 = zext v3 i256;
        v5.i256 = sub v0 v4;")] [cl] [mainBefore]
#guard rejects "not the clone of f" [mainAfter, f, clone "f__constref_a1_g0" "a" (body := "
        v2.constref<i64> = const.index v1 1.i256;
        v3.i64 = const.load v2;
        v4.i256 = zext v3 i256;
        v5.i256 = add v0 v4;")] [cl] [mainBefore]
#guard rejects "not the clone of f" [mainAfter, f, clone "f__constref_a1_g0" "a" (v := 4)] [cl] [mainBefore]
-- the clone is of another parameter, or of a function the section lacks
#guard rejects "not the clone of f" [mainAfter, f, cloneA] [⟨"f__constref_a1_g0", "f", 0⟩] [mainBefore]
#guard rejects "not the clone of nothing" [mainAfter, f, cloneA] [⟨"f__constref_a1_g0", "nothing", 1⟩] [mainBefore]
#guard rejects "not the clone of f" [mainAfter, f, cloneA] [⟨"f__constref_a1_g0", "f", 7⟩] [mainBefore]
-- a clone named as another function
#guard rejects "not the clone of f" [mainBefore, f, cloneA] [⟨"f", "f", 1⟩] [mainBefore]
-- a clone the section lacks
#guard rejects "not the clone of f" [mainBefore, f] [cl] [mainBefore]
-- a caller that does not call the clone, or calls another function
#guard rejects "not the caller as it was" [mainBefore, f, cloneA] [cl] [mainBefore]
#guard rejects "not the caller as it was" [mainBefore "v6.i256 = call %f__constref_a1_g1 7.i256 v0;", f, cloneA, cloneB] [cl, clB]
  [mainBefore]
-- a caller that is not the caller as it was
#guard rejects "not the caller as it was" [mainBefore "v6.i256 = call %f__constref_a1_g0 8.i256 v0;", f, cloneA] [cl] [mainBefore]
-- a function that is not a caller of the step calls a clone
#guard rejects "calls a clone" [mainAfter, f, cloneA] [cl] []
#guard rejects "calls a clone" [mainAfter, f, cloneA, "
func private %g() -> i256 {
    block0:
        v0.constref<[i64; 3]> = const.ref $a;
        v6.i256 = call %f__constref_a1_g0 1.i256 v0;
        return v6;
}"] [cl] [mainBefore]
-- the entry is a clone
#guard !ConstRef.secCheck ⟨(secOf [mainBefore, f, cloneA]).module, "f__constref_a1_g0", []⟩ [cl] []
-- a variable that a phi also defines is no static one: the call stays the original's
#guard rejects "not the caller as it was"
  [ "
func private %main() {
    block0:
        v0.constref<[i64; 3]> = const.ref $a;
        jump block1;
    block1:
        v0.constref<[i64; 3]> = phi (v0 block0);
        v6.i256 = call %f__constref_a1_g0 7.i256 v0;
        evm_stop;
}", f, cloneA] [cl]
  [ "
func private %main() {
    block0:
        v0.constref<[i64; 3]> = const.ref $a;
        jump block1;
    block1:
        v0.constref<[i64; 3]> = phi (v0 block0);
        v6.i256 = call %f 7.i256 v0;
        evm_stop;
}"]


/-! ## The first pass of the constref group (place 0) -/

/-- The object after the group: the section after the pass in the runtime, the caller alone in the constructor section. -/
def after : H.Object := ⟨secOf [mainBefore], secOf [mainAfter, f, cloneA]⟩

/-- The steps of the constref group with place 0 as the pass the record lists. -/
def pass0 (steps : List Group.Sub) (added : Clone.Added) (dropped : Prune.Dropped := ⟨[], []⟩) : List Group.Step :=
  (Group.empty Group.constrefPasses).set 0 (.step ⟨steps, dropped, added⟩)

def lists : Group.Sub := ⟨"constref_specialize", ⟨[], [fnOf mainBefore]⟩, {}⟩

#guard Group.check Group.constrefPasses (pass0 [lists] ⟨[], [cl]⟩) after
#guard (Group.why Group.constrefPasses (pass0 [lists] ⟨[], [cl]⟩) after).isNone
-- the object before the pass has no clone, and the caller as it was
#guard ((Group.before (pass0 [lists] ⟨[], [cl]⟩) after).runtime.module.func? cl.name).isNone
#guard (Group.before (pass0 [lists] ⟨[], [cl]⟩) after).runtime.module.func? "main" == some (fnOf mainBefore)
#guard (Group.before (pass0 [lists] ⟨[], [cl]⟩) after).runtime.module.funcs.length == 2
-- a clone nobody calls: no step lists a caller
#guard Group.check Group.constrefPasses (pass0 [] ⟨[], [cl]⟩) ⟨secOf [mainBefore], secOf [mainBefore, f, cloneA]⟩
-- the pass that adds nothing, a step that lists no function
#guard Group.check Group.constrefPasses (Group.empty Group.constrefPasses) after
-- refused: a step of another kind, two steps, a function dropped, an unread step, a clone the object lacks
#guard !Group.check Group.constrefPasses (pass0 [⟨"sccp_fold", lists.changed, {}⟩] ⟨[], [cl]⟩) after
#guard (Group.why Group.constrefPasses (pass0 [⟨"sccp_fold", lists.changed, {}⟩] ⟨[], [cl]⟩) after).any
  fun (p, sec, r) => p == "constref_specialize" && sec == "runtime" && has r "no checker for the step kind sccp_fold"
#guard !Group.check Group.constrefPasses (pass0 [lists, lists] ⟨[], [cl]⟩) after
#guard (Group.why Group.constrefPasses (pass0 [lists, lists] ⟨[], [cl]⟩) after).any fun (_, _, r) => has r "more than one step"
#guard !Group.check Group.constrefPasses (pass0 [lists] ⟨[], [cl]⟩ ⟨[], [fnOf f]⟩) after
#guard (Group.why Group.constrefPasses (pass0 [lists] ⟨[], [cl]⟩ ⟨[], [fnOf f]⟩) after).any fun (_, _, r) => has r "the pass drops no function"
#guard !Group.check Group.constrefPasses ((Group.empty Group.constrefPasses).set 0 (.unread "x")) after
#guard Group.why Group.constrefPasses ((Group.empty Group.constrefPasses).set 0 (.unread "x")) after ==
  some ("constref_specialize", "", "x")
#guard !Group.check Group.constrefPasses (pass0 [lists] ⟨[], [cl]⟩) ⟨secOf [mainBefore], secOf [mainAfter, f]⟩
#guard (Group.why Group.constrefPasses (pass0 [lists] ⟨[], [cl]⟩) ⟨secOf [mainBefore], secOf [mainAfter, f]⟩).any
  fun (_, sec, r) => sec == "runtime" && has r "not the clone of f"
-- a clone listed for the constructor section, which the object lacks there
#guard !Group.check Group.constrefPasses (pass0 [lists] ⟨[cl], [cl]⟩) after
-- the pass is the only one of the group that lists a clone (every other pass refuses an added function)
#guard (Group.constrefPasses.zipIdx.all fun (pc, i) =>
  i == 0 || !pc.check after (.step ⟨[], ⟨[], []⟩, ⟨[], [cl]⟩⟩))

end Fe.Sonatina.Stage3.Place.ConstRef.Tests
