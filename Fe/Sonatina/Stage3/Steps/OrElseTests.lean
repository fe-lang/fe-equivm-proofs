import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.H.Parse

/-!
# Tests of the step checkers that try two alternatives, one function at a time (`s3/smallfix`)

`Group.SubCheck.orElse a b` accepts a step when each function it lists, as a step of its own, is accepted by `a` or by `b`
(`Sub.perFunction`).  It was whole-step: `a.check h s || b.check h s`, so a step whose functions needed different alternatives was
refused although each function was accepted alone.  The four checkers built with it, each by the pass it serves:

| step kind | `a` | `b` | function that needs `a` only | function that needs `b` only |
|---|---|---|---|---|
| `cfg_cleanup` (`cleanupAs`) | `Merge` | `TrivPhi` | blocks merged | a trivial phi removed |
| `sccp_fold` (`sccpFoldAs`) | `GepFold` | `SccpAlias` | a `gep` made a `bitcast`, input not in strict SSA form | an add of two immediates folded |
| `gvn_prune` (`gvnPruneAs`) | `GvnPrune` | `rangePruneAs` | a value compared with its own cancellation | a loop bound the compiler's range claim gives |
| `aggregate_scalarize` | `aggAliasAs` | `adceAs` | an aggregate phi split into field phis | a branch both of whose targets jump to one block |

For each: a step of one function that needs `a`, and one that needs `b`, are accepted as before; two functions that need `a` are
accepted by `a` (as before); the step of both, in either order and across the two sections, is refused by `a` and by `b` and accepted
by the checker; a function neither accepts, alone or among accepted ones, refuses the step, and the reason names that function with
the reason of each checker.  The facts of a step are found by the name of each function (`gvn_prune`: the claim of the loop
function, with the claim of the other function beside it or lacking, and under the wrong name).  The passes that use them
(`cfgCleanupPass`, `sccpPass`, the `aggregate_scalarize` pass, `licm`'s `cfg_cleanup` step, the `gvn` pass) accept the mixed step.
-/

namespace Fe.Sonatina.Stage3.Place.Group.OrElseTests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\ntype @p = {i256, i256};\n"

def modOf (fns : List String) : HModule :=
  match H.Parse.parseModule (hdr ++ "\n".intercalate fns) with
  | .ok m => m
  | .error e => panic! e

/-- A function before and after a step, as the texts of the two functions. -/
structure Pair where
  pre : String
  post : String

/-- The pair of the texts, the function called `name` (`@N@` is its name in the texts). -/
def mk (pre post : String) (name : String) : Pair := ⟨pre.replace "@N@" name, post.replace "@N@" name⟩

/-- The object after the step, with the functions `post` in its constructor section and its runtime. -/
def objOf (init runtime : List Pair) : H.Object :=
  let sec (ps : List Pair) : HSection := { module := modOf (ps.map (·.post)), entry := "main", symbols := [] }
  ⟨sec init, sec runtime⟩

/-- The step of the kind `kind` that lists the functions `init` and `runtime`, as they were. -/
def stepOf (kind : String) (init runtime : List Pair) (facts : OptFacts.SubFacts := {}) : Sub :=
  ⟨kind, ⟨(modOf (init.map (·.pre))).funcs, (modOf (runtime.map (·.pre))).funcs⟩, facts⟩

/-- A checker's verdict on the step and its reason; the two must agree. -/
def run (sc : SubCheck) (init runtime : List Pair) (facts : OptFacts.SubFacts := {}) : Bool × Option (String × String) :=
  let h := objOf init runtime
  let s := stepOf sc.kind init runtime facts
  (sc.check h s, sc.why h s)

def accepted (r : Bool × Option (String × String)) : Bool := r.1 && r.2.isNone
def refused (r : Bool × Option (String × String)) : Bool := !r.1 && r.2.isSome

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def expect (what : String) (b : Bool) : IO Unit := unless b do throw (IO.userError what)

/-- The scheme of every use: `x` needs `a` only, `y` needs `b` only, `z` neither.  `facts` is the step's. -/
def scheme (use : String) (sc a b : SubCheck) (x y z : String → Pair) (facts : OptFacts.SubFacts := {}) : IO Unit := do
  let (xf, yg, zh, xk) := (x "f", y "g", z "h", x "k")
  -- one function: each alternative's, as before
  expect s!"{use}: x alone" (accepted (run sc [] [xf] facts) && accepted (run a [] [xf] facts) && refused (run b [] [xf] facts))
  expect s!"{use}: y alone" (accepted (run sc [] [yg] facts) && refused (run a [] [yg] facts) && accepted (run b [] [yg] facts))
  expect s!"{use}: x and x" (accepted (run sc [] [xf, xk] facts) && accepted (run a [] [xf, xk] facts))
  -- the mixed step: refused by each alternative, accepted by the checker, in either order and across the sections
  for (what, init, runtime) in [("x, y", [], [xf, yg]), ("y, x", [], [yg, xf]), ("init x, runtime y", [xf], [yg]),
      ("init y, runtime x", [yg], [xf]), ("both sections", [xf, yg], [yg, xf])] do
    expect s!"{use}: {what}: a refuses" (refused (run a init runtime facts))
    expect s!"{use}: {what}: b refuses" (refused (run b init runtime facts))
    expect s!"{use}: {what}: accepted" (accepted (run sc init runtime facts))
  -- a function neither accepts: alone, and among accepted ones; the reason names it, with both reasons
  let ra := (run a [] [zh] facts).2
  let rb := (run b [] [zh] facts).2
  expect s!"{use}: z alone: refused" (refused (run sc [] [zh] facts))
  expect s!"{use}: z alone: the reasons are a's and b's" (match ra, rb with
    | some (sec, ra), some (_, rb) => (run sc [] [zh] facts).2 == some (sec, s!"{ra} (the other checker: {rb})")
    | _, _ => false)
  for (what, init, runtime) in [("x, y, z", [], [xf, yg, zh]), ("z, x, y", [], [zh, xf, yg]), ("x, z, y", [], [xf, zh, yg]),
      ("init z", [zh], [xf, yg])] do
    match (run sc init runtime facts) with
    | (false, some (sec, r)) =>
      expect s!"{use}: {what}: section {sec}" (sec == (if init.isEmpty then "runtime" else "init"))
      expect s!"{use}: {what}: names h: {r}" (r.startsWith "h: " && has r "(the other checker: h: ")
    | r => throw (IO.userError s!"{use}: {what}: expected a refusal, got {repr r}")

/-! ## `cfg_cleanup`: `Merge` or `TrivPhi` -/

def linPre : String := "
func private %@N@(v0.i256) -> i256 {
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

def linPost : String := "
func private %@N@(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i256 = mul v1 v1;
        v3.i256 = sub v2 v0;
        return v3;
}
"

def loopPre : String := "
func private %@N@(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0);
        v2.i256 = shl 5.i256 v1;
        jump block2;

    block2:
        v3.i256 = phi (v5 block2) (v1 block1);
        v5.i256 = add v3 v2;
        v6.i1 = lt v5 v0;
        br v6 block2 block3;

    block3:
        return v5;
}
"

def loopPost : String := "
func private %@N@(v0.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v2.i256 = shl 5.i256 0.i256;
        jump block2;

    block2:
        v3.i256 = phi (v5 block2) (0.i256 block1);
        v5.i256 = add v3 v2;
        v6.i1 = lt v5 v0;
        br v6 block2 block3;

    block3:
        return v5;
}
"

def cleanX : String → Pair := mk linPre linPost
def cleanY : String → Pair := mk loopPre loopPost
def cleanZ : String → Pair := mk loopPre (loopPost.replace "shl 5.i256 0.i256" "shl 6.i256 0.i256")

-- the pairs are what they are called
#guard accepted (run (mergeAs "cfg_cleanup") [] [cleanX "f"]) && refused (run (trivPhiAs "cfg_cleanup") [] [cleanX "f"])
#guard refused (run (mergeAs "cfg_cleanup") [] [cleanY "f"]) && accepted (run (trivPhiAs "cfg_cleanup") [] [cleanY "f"])
#guard refused (run (mergeAs "cfg_cleanup") [] [cleanZ "f"]) && refused (run (trivPhiAs "cfg_cleanup") [] [cleanZ "f"])

#eval scheme "cfg_cleanup" (cleanupAs "cfg_cleanup") (mergeAs "cfg_cleanup") (trivPhiAs "cfg_cleanup") cleanX cleanY cleanZ

/-! ## `sccp_fold`: `GepFold` or `SccpAlias` -/

def foldFn (body : String) : String := "
func private %@N@(v0.i256) -> i256 {
    block0:
        @B@
        return v9;
}
".replace "@B@" body

/-- A `gep` with zero indices made a `bitcast`, in a function that defines `v1` twice: `GepFold` reads no SSA form, `SccpAlias` refuses
    the input. -/
def gepFn (op : String) : String := "
func private %@N@(v0.*[i256; 4]) -> *i256 {
    block0:
        v1.*i256 = @OP@;
        v1.*i256 = @OP@;
        return v1;
}
".replace "@OP@" op

def sccpX : String → Pair := mk (gepFn "gep v0 0.i64 0.i64") (gepFn "bitcast v0 *i256")
def sccpY : String → Pair :=
  mk (foldFn "v1.i256 = add 1.i256 2.i256;\n        v9.i256 = add v0 v1;") (foldFn "v9.i256 = add v0 3.i256;")
def sccpZ : String → Pair :=
  mk (foldFn "v1.i256 = add 1.i256 2.i256;\n        v9.i256 = add v0 v1;") (foldFn "v9.i256 = add v0 4.i256;")

#eval scheme "sccp_fold" (sccpFoldAs "sccp_fold") (gepFoldAs "sccp_fold")
  (.ofUpdate "sccp_fold" SccpAlias.checkUpdate SccpAlias.checkUpdate_sound (whyBoth SccpAlias.whyFunc)) sccpX sccpY sccpZ

/-! ## `gvn_prune`: `GvnPrune` or the range claims -/

/-- `v3 = gt v0 (sub (add v0 32) 32)` is false: a value against itself once a cancellation is read; no range claim decides it. -/
def selfPre : String := "
func private %@N@(v0.i256) -> i256 {
block0:
    v1.i256 = add v0 32.i256;
    v2.i256 = sub v1 32.i256;
    v3.i1 = gt v0 v2;
    br v3 block1 block2;

block1:
    return 1.i256;

block2:
    return v0;
}
"
def selfPost : String := "
func private %@N@(v0.i256) -> i256 {
block0:
    v1.i256 = add v0 32.i256;
    v2.i256 = sub v1 32.i256;
    v3.i1 = gt v0 v2;
    jump block2;

block2:
    return v0;
}
"

/-- A loop that exits on `ne v1 8`: only the compiler's claim `v1 ∈ [0, 8]` at the header decides `lt v1 8` in the body. -/
def neLoop (b : String) : String := "
func private %@N@(v0.i1) -> i256 {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0) (v4 block3);
        v2.i1 = ne v1 8.i256;
        br v2 block2 block5;

    block2:
        br v0 block6 block3;

    block6:
        v3.i1 = lt v1 8.i256;
        @B@

    block3:
        v4.i256 = add v1 1.i256;
        jump block1;

    block4:
        evm_revert_word 1.i256 1.i256;

    block5:
        return v1;
}
".replace "@B@" b

/-- The compiler's range claim of the loop function `name`: `v1 ∈ [0, 8]` at the entry of `block1`. -/
def claim (name : String) : OptFacts.FuncFacts :=
  { func := name, ranges := some { unreachable := [], entry := [(1, [⟨1, (0, 8), (0, 8)⟩])], guardedSubs := [] } }

def gvnX : String → Pair := mk selfPre selfPost
def gvnY : String → Pair := mk (neLoop "br v3 block3 block4;") (neLoop "jump block3;")
def gvnZ : String → Pair := mk selfPre (selfPost.replace "return v0;" "return 5.i256;")

/-- The claims of every function the test names, in both sections: `f` (which needs none), `g` (which needs its own). -/
def bothClaims : OptFacts.SubFacts := { init := [claim "f", claim "g"], runtime := [claim "f", claim "g"] }

#eval scheme "gvn_prune" (gvnPruneAs "gvn_prune") (.ofUpdate "gvn_prune" GvnPrune.checkUpdate GvnPrune.checkUpdate_sound GvnPrune.whyUpdate)
  (rangePruneAs "gvn_prune") gvnX gvnY gvnZ bothClaims

-- The facts of each function are the ones of its own name: the claim of `g` alone (none for `f`, which needs none), the claims
-- of both, the claim of `f` alone, none, and `g`'s claim under the name `f`.
#eval show IO Unit from do
  let sc := gvnPruneAs "gvn_prune"
  let (xf, yg) := (gvnX "f", gvnY "g")
  let step (facts : OptFacts.SubFacts) := run sc [] [xf, yg] facts
  expect "facts: g's claim" (accepted (step { runtime := [claim "g"] }))
  expect "facts: both claims" (accepted (step { runtime := [claim "f", claim "g"] }))
  expect "facts: g's claim first" (accepted (step { runtime := [claim "g", claim "f"] }))
  expect "facts: f's claim only" (refused (step { runtime := [claim "f"] }))
  expect "facts: none" (refused (step {}))
  expect "facts: g's claim under f's name" (refused (step { runtime := [{ claim "g" with func := "f" }] }))
  expect "facts: g's claim in the other section" (refused (step { init := [claim "g"] }))
  -- the reason of the refused step names `g`, which the range check refuses without its claim, with the reason of `GvnPrune`
  match (step { runtime := [claim "f"] }).2 with
  | some (sec, r) => expect s!"facts: the reason {r}" (sec == "runtime" && r.startsWith "g: " && has r "(the other checker: g: a decided condition is not decided")
  | none => throw (IO.userError "facts: no reason")

/-! ## `aggregate_scalarize`: `aggAliasAs` or `adceAs` -/

def diamond (join : String) : String := "
func private %@N@(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = eq v0 0.i256;
        br v2 block1 block2;
    block1:
        v3.@p = agg.make @p v0 v1;
        jump block3;
    block2:
        v4.@p = agg.make @p v1 v0;
        jump block3;
    block3:
@J@}
".replace "@J@" join

/-- An aggregate phi of two makes, split into a phi per field (the old make dead). -/
def preJoin : String := "        v5.@p = phi (v3 block1) (v4 block2);
        v6.i256 = extract_value v5 0.i256;
        v7.i256 = extract_value v5 1.i256;
        v8.i256 = add v6 v7;
        return v8;
"
def postJoin : String := "        v10.i256 = phi (v0 block1) (v1 block2);
        v11.i256 = phi (v1 block1) (v0 block2);
        v12.@p = agg.make @p v10 v11;
        v8.i256 = add v10 v11;
        return v8;
"

/-- A branch whose two targets jump to the same block is collapsed to a jump, and the empty blocks are removed. -/
def collapsePre : String := "
func private %@N@(v0.i256) -> i256 {
    block0:
        v1.i1 = is_zero v0;
        br v1 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        return v0;
}
"
def collapsePost : String := "
func private %@N@(v0.i256) -> i256 {
    block0:
        jump block3;

    block3:
        return v0;
}
"

def aggX : String → Pair := mk (diamond preJoin) (diamond postJoin)
def aggY : String → Pair := mk collapsePre collapsePost
def aggZ : String → Pair :=
  mk (foldFn "v9.i256 = add v0 1.i256;") (foldFn "v9.i256 = add v0 2.i256;")

def aggScalarize : SubCheck := .orElse "aggregate_scalarize" (aggAliasAs "aggregate_scalarize") (adceAs "aggregate_scalarize")

#eval scheme "aggregate_scalarize" aggScalarize (aggAliasAs "aggregate_scalarize") (adceAs "aggregate_scalarize") aggX aggY aggZ

/-! ## The passes -/

/-- A pass of a group accepts the step of the kind `kind` that lists `runtime`, and its reason for refusing it. -/
def passRun (pc : PassCheck) (kind : String) (runtime : List Pair) (facts : OptFacts.SubFacts := {}) :
    Bool × Option (String × String × String) :=
  let h := objOf [] runtime
  let c : Step := .step ⟨[stepOf kind [] runtime facts], ⟨[], []⟩, ⟨[], []⟩⟩
  (pc.check h c, pc.why h c)

#eval show IO Unit from do
  for (what, pc, kind, x, y, z, facts) in
      [("cfg_cleanup", some cfgCleanupPass, "cfg_cleanup", cleanX, cleanY, cleanZ, ({} : OptFacts.SubFacts)),
       ("sccp", some sccpPass, "sccp_fold", sccpX, sccpY, sccpZ, {}),
       ("aggregate_scalarize", aggregatePasses[2]?, "aggregate_scalarize", aggX, aggY, aggZ, {}),
       ("licm's cfg_cleanup", rawPasses[4]?, "cfg_cleanup", cleanX, cleanY, cleanZ, {}),
       ("gvn", rawPasses[3]?, "gvn_prune", gvnX, gvnY, gvnZ, bothClaims)] do
    let some pc := pc | throw (IO.userError s!"{what}: no such pass")
    let (xf, yg, zh) := (x "f", y "g", z "h")
    expect s!"{what}: the mixed step" ((passRun pc kind [xf, yg] facts) == (true, none))
    match passRun pc kind [xf, yg, zh] facts with
    | (false, some (name, "runtime", r)) =>
      expect s!"{what}: the reason {r}" (name == pc.name && r.startsWith s!"{kind}: h: " && has r "(the other checker: h: ")
    | r => throw (IO.userError s!"{what}: expected a refusal naming h, got {repr r}")

end Fe.Sonatina.Stage3.Place.Group.OrElseTests
