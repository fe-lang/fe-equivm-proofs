import Fe.Sonatina.Stage3.Steps.ModRead
import Fe.Sonatina.Stage3.Steps.SelectRead

/-!
# Tests of the version-16 reader: the profile and the module optimizer's record (`s4/modsteps`)

On FeConstant's sidecar at the module schedule `cfg` (`ModTests/FeConstant.cfg.sidecar.json`, `s4/v24/rungs/cfg/FeConstant`) and edited copies:

- the profile is read (`-O1`'s: the experimental schedule replaced the module schedule, so the record's passes are not the
  profile's, which the scripts' lint reports); the record replays from `ir_unoptimized` to `ir` and is two passes,
  `fold_fresh` (nothing) and `cfg_cleanup` (one step listing 55 functions in both sections); `ModOpt.check` accepts it;
- each function of `ir_unoptimized`, read alone from its text with the module's struct table, is the function
  `Select.moduleOfUnoptimized` reads, so the record's texts and `U` meet in `Select.check`;
- refused by the reader, with the pass and the function: an edit that inserts other text, a function step left out, an edit
  past the end of a text, two edits that touch, a step of a kind the pass does not have, a removed function that is not one;
  and a profile with an unknown key, an unknown name, or a module step with passes that is not `func_passes`;
- `ModText.applyEdits` and `ModText.rebuild` on small texts (a full inlined call with two results and two returns, a callee
  that never returns, the splices and `remove`).
-/

namespace Fe.Sonatina.Stage3.Place.ModRead.Tests

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.ModText

def cfgPath : String := "Fe/Sonatina/Stage3/Steps/ModTests/FeConstant.cfg.sidecar.json"

def expect (what : String) (b : Bool) : IO Unit := unless b do throw (IO.userError what)

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- The reader refuses the text, with a reason that contains each of `subs`. -/
def refuses (what text : String) (subs : List String) : IO Unit :=
  match recordOf text with
  | .ok _ => throw (IO.userError s!"{what}: read")
  | .error e => expect s!"{what}: the reason {e}" (subs.all (has e))

/-- The sidecar with `f` applied to its JSON. -/
def edit (text : String) (f : Json → Json) : IO String := do
  return (f (← IO.ofExcept (Json.parse text))).compress

/-- The JSON with `f` applied to the value at `k`. -/
def modKey (k : String) (f : Json → Json) (j : Json) : Json := j.setObjVal! k (f (j.getObjValD k))

def modArr (i : Nat) (f : Json → Json) (j : Json) : Json :=
  match j with
  | .arr a => .arr (a.modify i f)
  | j => j

/-- The JSON object without the key `k`. -/
def dropKey (k : String) : Json → Json
  | .obj kvs => Json.mkObj (kvs.toList.filter fun (k', _) => k' != k)
  | j => j

/-- The JSON of the record's pass `i`. -/
def modPass (i : Nat) (f : Json → Json) : Json → Json := modKey "module_steps" (modKey "passes" (modArr i f))

/-! ## The record of FeConstant at `cfg` -/

#eval show IO Unit from do
  let text ← IO.FS.readFile cfgPath
  let (profile, mo) ← IO.ofExcept (recordOf text)
  expect "the profile" (profile.name == "O1" && profile.level == "O1" && profile.lateCleanup == "speed" &&
    profile.returnDataSizeBound && profile.objectModuleFacts && profile.scalarizeModuleFacts &&
    profile.sccpRemovesDeadCalls && profile.gvnMergesCalls && profile.gvnMergesObjectReads && profile.objectNoaliasRoots &&
    [profile.calldataSizeBound, profile.codeSizeBound, profile.extCodeSizeBound, profile.msizeBound].all
      (· == some (2 ^ 62 - 1)) && profile.switches.length == 12)
  expect "the record is not the profile's schedule" (profile.passKinds != mo.map (·.name))
  expect "two passes" (mo.map (·.name) == ["fold_fresh", "cfg_cleanup"])
  match mo with
  | [p0, ⟨_, .step c⟩] =>
    expect "fold_fresh changed nothing" p0.isEmpty
    let ok := match c.steps with
      | [s] => s.kind == "cfg_cleanup" && s.changed.init.length == 55 && s.changed.init == s.changed.runtime &&
          c.dropped.isEmpty && c.added.isEmpty
      | _ => false
    expect "one cfg_cleanup step of 55 functions in both sections" ok
  | _ => throw (IO.userError "the record's shape")
  let U ← IO.ofExcept (Select.moduleOfUnoptimized text)
  let M ← IO.ofExcept (Select.moduleOf text)
  expect "ModOpt.check accepts" (ModOpt.check U M mo [] [])
  expect "ModOpt.why: none" (ModOpt.why U M mo [] []).isNone
  -- each function of `ir_unoptimized`, read alone, is `U`'s
  let json ← IO.ofExcept (Json.parse text)
  let mt ← IO.ofExcept (ModuleText.parse (← IO.ofExcept (json.getObjValAs? String "ir_unoptimized")))
  let table := (← IO.ofExcept (S13.parseDeclsText mt.decls)).structs
  for (f, t) in mt.funcs do
    let g ← IO.ofExcept (funcOf table f t)
    expect s!"%{f} read alone is U's" (U.module.func? f == some g)
  expect "every function of U" (mt.funcs.size == U.module.funcs.length)

/-! ## Refused by the reader -/

/-- The first function step of `cfg_cleanup`'s step, with `f` applied. -/
def modFirstFunc (f : Json → Json) : Json → Json :=
  modPass 1 (modKey "steps" (modArr 0 (modKey "funcs" (modArr 0 f))))

#eval show IO Unit from do
  let text ← IO.FS.readFile cfgPath
  let json ← IO.ofExcept (Json.parse text)
  let first := ((((((json.getObjValD "module_steps").getObjValD "passes").getArrVal? 1).toOption.getD .null
    |>.getObjValD "steps").getArrVal? 0).toOption.getD .null |>.getObjValD "funcs").getArrVal? 0 |>.toOption.getD .null
  let f := (first.getObjValAs? String "func").toOption.getD ""
  expect "a first function step" (f != "")
  -- an edit that inserts another text: the replay is not `ir`'s, named by the pass and the function
  refuses "another inserted text"
    (← edit text (modFirstFunc (modKey "edits" (modArr 0 (modArr 2 fun _ => .str "        jump block1;\n")))))
    ["pass 1 (cfg_cleanup)", s!"%{f}", "not ir's"]
  -- the function step left out: the function's text is `ir_unoptimized`'s, which no pass changed
  refuses "a function step left out"
    (← edit text (modPass 1 (modKey "steps" (modArr 0 (modKey "funcs" fun
      | .arr a => .arr (a.extract 1 a.size)
      | j => j)))))
    ["no pass", s!"%{f}", "not ir's"]
  -- an edit past the end of the text
  refuses "an edit past the end" (← edit text (modFirstFunc (modKey "edits" fun _ => Json.arr #[Json.arr #[toJson 1000, toJson 1, .str ""]])))
    ["pass 1 (cfg_cleanup)", s!"%{f}", "removes"]
  -- two edits that touch
  refuses "touching edits"
    (← edit text (modFirstFunc (modKey "edits" fun _ => Json.arr #[Json.arr #[toJson 2, toJson 1, .str ""], Json.arr #[toJson 3, toJson 1, .str ""]])))
    ["pass 1 (cfg_cleanup)", s!"%{f}", "touches"]
  -- a step of a kind the pass does not have
  refuses "a step kind" (← edit text (modPass 1 (modKey "steps" (modArr 0 (modKey "kind" fun _ => .str "sccp_fold")))))
    ["cfg_cleanup", "a step sccp_fold"]
  -- a removed function that is not one
  refuses "a removed function" (← edit text (modPass 0 (modKey "removed" fun _ => toJson ["nothing"])))
    ["pass 0 (fold_fresh)", "%nothing"]
  -- the profile: an unknown key, an unknown name, a module step with passes that is not `func_passes`
  refuses "a profile key" (← edit text (modKey "profile" fun j => j.setObjVal! "extra" (.bool true))) ["profile", "extra"]
  refuses "a profile name" (← edit text (modKey "profile" (modKey "name" fun _ => .str "fast"))) ["profile", "fast"]
  -- the eleven keys of `passes`: one left out (version 15 had five), a gate that is no Boolean, a bound that is no
  -- natural number or not below 2^64
  let passes (f : Json → Json) := modKey "profile" (modKey "passes" f)
  refuses "a gate left out" (← edit text (passes (dropKey "msize_bound"))) ["profile", "passes", "no key msize_bound"]
  refuses "the five-key passes" (← edit text (passes fun _ => Json.mkObj
    [("return_data_size_bound", .bool true), ("object_module_facts", .bool true), ("scalarize_module_facts", .bool true),
     ("sccp_removes_dead_calls", .bool true), ("gvn_merges_calls", .bool true)])) ["profile", "passes", "no key"]
  refuses "a gate that is no Boolean" (← edit text (passes (modKey "object_noalias_roots" fun _ => toJson 1))) ["profile"]
  refuses "a bound that is a string" (← edit text (passes (modKey "calldata_size_bound" fun _ => .str "7"))) ["profile"]
  refuses "a bound that is a fraction" (← edit text (passes (modKey "code_size_bound" fun _ => .num ⟨15, 1⟩))) ["profile"]
  refuses "a bound past a u64" (← edit text (passes (modKey "ext_code_size_bound" fun _ => toJson (2 ^ 64))))
    ["profile", "ext_code_size_bound", "2^64"]
  refuses "a module step's passes"
    (← edit text (modKey "profile" (modKey "module" (modKey "steps"
      (modArr 0 fun _ => Json.mkObj [("kind", .str "inline"), ("passes", toJson ["sccp"])])))))
    ["profile", "inline has passes"]

-- The verified profile's bounds: `CalldataFits` and `CodeFits` are `2^64 - 1`, the other two assume nothing.
#eval show IO Unit from do
  let text ← IO.FS.readFile cfgPath
  let verified ← edit text (modKey "profile" (modKey "passes" fun j =>
    ((j.setObjVal! "calldata_size_bound" (toJson (2 ^ 64 - 1))).setObjVal! "code_size_bound" (toJson (2 ^ 64 - 1))
      |>.setObjVal! "ext_code_size_bound" .null |>.setObjVal! "msize_bound" .null)))
  let (profile, _) ← IO.ofExcept (recordOf verified)
  expect "the bounds" (profile.calldataSizeBound == some (2 ^ 64 - 1) && profile.codeSizeBound == some (2 ^ 64 - 1) &&
    profile.extCodeSizeBound.isNone && profile.msizeBound.isNone)

/-! ## Texts -/

#guard applyEdits "a\nb\nc\nd\n" [(1, 1, "B\nB2\n"), (3, 0, "e\n")] == .ok "a\nB\nB2\nc\ne\nd\n"
#guard applyEdits "a\nb\n" [(0, 2, "")] == .ok ""
#guard (applyEdits "a\nb\n" [(0, 1, ""), (1, 1, "")]).toOption.isNone
#guard (applyEdits "a\nb\n" [(0, 1, "x")]).toOption.isNone

def callerText : String := "func private %entry(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        (v2.i256, v3.i256) = call %two v1;
        v4.i256 = add v2 v3;
        return v4;
}
"

def twoText : String := "func private %two(v0.i256) -> (i256, i256) {
    block0:
        v1.i1 = is_zero v0;
        br v1 block1 block2;

    block1:
        return (v0, 1.i256);

    block2:
        v2.i256 = add v0 2.i256;
        return (v2, v0);
}
"

def twoAfter : String := "func private %entry(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        jump block2;

    block2:
        v5.i1 = is_zero v1;
        br v5 block3 block4;

    block3:
        jump block1;

    block4:
        v7.i256 = add v1 2.i256;
        jump block1;

    block1:
        v10.i256 = phi (1.i256 block3) (v1 block4);
        v9.i256 = phi (v1 block3) (v7 block4);
        v4.i256 = add v9 v10;
        return v4;
}
"

-- two results and two returns: the result phis, last result first, each operand the copy of a return's
#guard rebuild callerText twoText
    { callee := "two", block := 0, index := 1, shape := "full", blocks := [(0, 2, 3)],
      values := [(1, 5, 1), (2, 7, 1)], cont := some 1, returns := [1, 2], results := ["v9", "v10"] } ==
  .ok twoAfter

def spliceCallee : String := "func private %inc(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        return v1;
}
"

def spliceCaller : String := "func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = call %inc v0;
        v2.i256 = mul v1 v1;
        return v2;
}
"

#guard rebuild spliceCaller spliceCallee
    { callee := "inc", block := 0, index := 0, shape := "splice", blocks := [],
      values := [(1, 7, 1)], cont := none, returns := [], results := ["v7"] } ==
  .ok "func private %f(v0.i256) -> i256 {\n    block0:\n        v7.i256 = add v0 1.i256;\n        v2.i256 = mul v7 v7;\n        return v2;\n}\n"

#guard rebuild spliceCaller spliceCallee
    { callee := "inc", block := 0, index := 0, shape := "splice_term", blocks := [],
      values := [(1, 7, 1)], cont := none, returns := [], results := [] } ==
  .ok "func private %f(v0.i256) -> i256 {\n    block0:\n        v7.i256 = add v0 1.i256;\n        return v7;\n}\n"

#guard rebuild "func private %f() {\n    block0:\n        call %g;\n        return;\n}\n" "func private %g() {\n    block0:\n        return;\n}\n"
    { callee := "g", block := 0, index := 0, shape := "remove", blocks := [], values := [], cont := none, returns := [],
      results := [] } == .ok "func private %f() {\n    block0:\n        return;\n}\n"

-- a callee that never returns: the continuation and the blocks only it reached are gone, with their phi operands
def abortCaller : String := "func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        call %stop v0;
        jump block2;

    block2:
        v1.i256 = phi (1.i256 block0) (2.i256 block1);
        return v1;
}
"

def stopCallee : String := "func private %stop(v0.i256) {
    block0:
        jump block1;

    block1:
        evm_revert v0 0.i256;
}
"

#guard rebuild abortCaller stopCallee
    { callee := "stop", block := 1, index := 0, shape := "full", blocks := [(0, 3, 2)],
      values := [], cont := none, returns := [], results := [] } ==
  .ok "func private %f(v0.i256) -> i256 {\n    block0:\n        br v0 block1 block2;\n\n    block1:\n        jump block3;\n\n    block3:\n        jump block4;\n\n    block4:\n        evm_revert v0 0.i256;\n\n    block2:\n        return 1.i256;\n}\n"

end Fe.Sonatina.Stage3.Place.ModRead.Tests
