import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.Trim

/-!
# Tests of cutting blocks after calls that never return (`s3/merge`)

`Cfg.checkTrimH` (and `Trim.whyFunc`, which must agree with it) on hand-written pairs in the IR text
syntax, read by the handover reader, and on two real pairs of corpus v18, the function pairs of
`post_evm_legalize_cfg_cleanup` at `-O0`: the `evm_return` after the call replaced by `unreachable;`, and
a `call %return_value` after the call dropped with its `unreachable;` kept.  A function never returns
here when the module has it with no `return` terminator.  Each rejected mutant is rejected for the reason
it should be.  The step checker `Trim.checkUpdate` on objects.  The corpus counts are
`scripts/MergeCount.lean`.
-/

namespace Fe.Sonatina.Stage3.Place.Trim.Tests

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def readMod (types text : String) : HModule :=
  match H.Parse.parseModule (types ++ text) with
  | .ok m => m
  | .error e => panic! e

/-- The check and the diagnostic, on the texts of the modules before and after: the pair is the first
    function of each, the functions that never return those of the module before. -/
def verdict (types pre post : String) : Bool × Option (String × String) :=
  let (m, m') := (readMod types pre, readMod types post)
  let (f, f') := (m.funcs.head?.getD default, m'.funcs.head?.getD default)
  let nr := neverReturns m
  (checkTrimH nr f f', whyFunc nr f f')

def accepts (what types pre post : String) : IO Unit := do
  let (b, w) := verdict types pre post
  unless b do fail s!"{what}: rejected: {repr w}"
  unless w.isNone do fail s!"{what}: accepted, but `why` gives {repr w}"

/-- Rejected, with the category `cat` and a detail that starts with `det`. -/
def rejects (what cat det types pre post : String) : IO Unit := do
  let (b, w) := verdict types pre post
  if b then fail s!"{what}: accepted"
  match w with
  | some (c, d) =>
    unless c == cat && d.startsWith det do fail s!"{what}: rejected for `{c}` ({d}), not `{cat}` ({det})"
  | none => fail s!"{what}: rejected, but `why` gives nothing"

/-! ## Hand-written pairs

`%g` never returns (a revert), `%h` returns, `%k` has a block that never returns and one that does. -/

def others : String := "
func private %g(v0.i256) {
    block0:
        evm_revert 0.i256 0.i256;
}

func private %h(v0.i256) {
    block0:
        return;
}

func private %k(v0.i256) {
    block0:
        br v0 block1 block2;

    block1:
        call %g v0;
        unreachable;

    block2:
        return;
}
"

def pre : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        call %g v1;
        v2.i256 = add v1 v1;
        return v2;
}
" ++ others

def post : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        call %g v1;
        unreachable;
}
" ++ others

/-- The call is the last statement, and the terminator is replaced. -/
def preLast : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        call %g v1;
        return v1;
}
" ++ others

/-- Two blocks, one cut; the other has a phi and is not touched. -/
def preTwo : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        call %g v0;
        v3.i256 = add v0 v0;
        jump block3;

    block2:
        v4.i256 = add v0 1.i256;
        jump block3;

    block3:
        v5.i256 = phi (v3 block1) (v4 block2);
        return v5;
}
" ++ others

def postTwo : String := "
func private %f(v0.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        call %g v0;
        unreachable;

    block2:
        v4.i256 = add v0 1.i256;
        jump block3;

    block3:
        v5.i256 = phi (v3 block1) (v4 block2);
        return v5;
}
" ++ others

#eval show IO Unit from do
  accepts "statements after the call dropped" "" pre post
  accepts "the terminator after the call replaced" "" preLast (post.replace "return v1;" "unreachable;")
  accepts "one of two blocks cut" "" preTwo postTwo
  accepts "nothing cut" "" pre pre
  -- the callee
  rejects "a call to a function that returns" "the call is to a function that may return" "block0: %h" ""
    (pre.replace "call %g v1;" "call %h v1;") (post.replace "call %g v1;" "call %h v1;")
  rejects "a call to a function with a returning block" "the call is to a function that may return" "block0: %k" ""
    (pre.replace "call %g v1;" "call %k v1;") (post.replace "call %g v1;" "call %k v1;")
  rejects "a call to a function the module lacks" "the call is to a function that may return" "block0: %zz" ""
    (pre.replace "call %g v1;" "call %zz v1;") (post.replace "call %g v1;" "call %zz v1;")
  -- the cut
  rejects "cut after a statement that is not a call" "the block does not end in a call" "block0" ""
    pre (post.replace "call %g v1;\n        unreachable;" "unreachable;")
  rejects "a statement kept after the call" "the block does not end in a call" "block0" ""
    pre (post.replace "call %g v1;" "call %g v1;\n        v2.i256 = add v1 v1;")
  rejects "a statement changed before the call" "the statements are not a prefix of the input's" "block0" ""
    pre (post.replace "add v0 1.i256" "add v0 2.i256")
  rejects "the statements of another block" "the statements are not a prefix of the input's" "block0" ""
    pre (post.replace "v1.i256 = add v0 1.i256;" "v1.i256 = add v0 3.i256;\n        v7.i256 = add v0 v0;")
  rejects "the terminator is not `unreachable`" "the terminator is not `unreachable`" "block0" ""
    pre (post.replace "unreachable;" "return v1;")
  rejects "the terminator a revert" "the terminator is not `unreachable`" "block0" ""
    pre (post.replace "unreachable;" "evm_revert 0.i256 0.i256;")
  rejects "an uncut block changed" "the terminator is not `unreachable`" "block2" ""
    preTwo (postTwo.replace "v4.i256 = add v0 1.i256;" "v4.i256 = add v0 2.i256;")
  rejects "a phi dropped" "phis differ" "block3" ""
    preTwo (postTwo.replace "v5.i256 = phi (v3 block1) (v4 block2);" "")
  rejects "a block cut and its phi operand changed" "phis differ" "block3" ""
    preTwo (postTwo.replace "(v3 block1)" "(v4 block1)")
  -- the function
  rejects "another name" "function name" "f2" "" pre (post.replace "%f(" "%f2(")
  rejects "another parameter" "parameters differ" "f" "" pre (post.replace "%f(v0.i256)" "%f(v9.i256)")
  rejects "another return type" "return types differ" "f" "" pre (post.replace "-> i256 {\n    block0:\n        v1" "{\n    block0:\n        v1")
  rejects "a block removed" "number of blocks differs" "f" "" preTwo
    (postTwo.replace "    block2:\n        v4.i256 = add v0 1.i256;\n        jump block3;\n\n" "")
  rejects "blocks reordered" "block ids differ" "block1 and block2" "" preTwo
    (postTwo.replace "    block1:\n        call %g v0;\n        unreachable;\n\n    block2:\n        v4.i256 = add v0 1.i256;\n        jump block3;\n"
      "    block2:\n        v4.i256 = add v0 1.i256;\n        jump block3;\n\n    block1:\n        call %g v0;\n        unreachable;\n")

/-! ## Real pairs of corpus v18 -/

def abTypes : String := "target = \"evm-ethereum-osaka\"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256, i256, i256};
type @layout_1 = {i256};
type @layout_2 = {i256, i256};
type @layout_3 = {i256};
type @layout_4 = {};
type @layout_5 = {@layout_4};
"

/-- `contract_recv_abi_Proxy_fallback` of `top265-O0/forward_delegatecall/Proxy` (runtime section), cut after the call to `__Proxy_recv_0_0`: before `post_evm_legalize_cfg_cleanup` and after it, and the callee. -/
def realTerminatorPre : String := r#"func private %contract_recv_abi_Proxy_fallback() {
    block0:
        v1.i256 = evm_code_size;
        v3.i256 = add v1 -32.i256;
        call %__Proxy_recv_0_0 v3;
        evm_return 0.i256 0.i256;
}
"#

def realTerminatorPost : String := r#"func private %contract_recv_abi_Proxy_fallback() {
    block0:
        v1.i256 = evm_code_size;
        v3.i256 = add v1 -32.i256;
        call %__Proxy_recv_0_0 v3;
        unreachable;
}
"#

def realTerminatorCallee : String := r#"func private %__Proxy_recv_0_0(v0.i256) {
    block0:
        v1.i256 = call %gas;
        call %forward_delegatecall v0 v1;
        unreachable;
}
"#

/-- `contract_recv_abi_Aborter_2` of `top265-O0/never_returning_recv_returns/Aborter` (runtime section), cut after the call to `__Aborter_recv_0_1`: before `post_evm_legalize_cfg_cleanup` and after it, and the callee. -/
def realStatementsPre : String := r#"func private %contract_recv_abi_Aborter_2() {
    block0:
        v1.i256 = evm_call_value;
        v2.i1 = eq v1 0.i256;
        v3.i1 = is_zero v2;
        br v3 block2 block3;

    block2:
        evm_revert 0.i256 0.i256;

    block3:
        v4.*@layout_5 = alloca @layout_5;
        call %decode_runtime_args__ga5fb v4;
        v6.i256 = call %__Aborter_recv_0_1;
        call %return_value__gac80 v6;
        unreachable;
}
"#

def realStatementsPost : String := r#"func private %contract_recv_abi_Aborter_2() {
    block0:
        v1.i256 = evm_call_value;
        v2.i1 = eq v1 0.i256;
        v3.i1 = is_zero v2;
        br v3 block2 block3;

    block2:
        evm_revert 0.i256 0.i256;

    block3:
        v4.*@layout_5 = alloca @layout_5;
        call %decode_runtime_args__ga5fb v4;
        v6.i256 = call %__Aborter_recv_0_1;
        unreachable;
}
"#

def realStatementsCallee : String := r#"func private %__Aborter_recv_0_1() -> i256 {
    block0:
        call %abort;
        unreachable;
}
"#


#eval show IO Unit from do
  accepts "`evm_return` after the call replaced" "" (realTerminatorPre ++ realTerminatorCallee)
    (realTerminatorPost ++ realTerminatorCallee)
  accepts "statements after the call dropped" abTypes (realStatementsPre ++ realStatementsCallee)
    (realStatementsPost ++ realStatementsCallee)
  rejects "the callee returns" "the call is to a function that may return" "block0: %__Proxy_recv_0_0" ""
    (realTerminatorPre ++ realTerminatorCallee.replace "unreachable;" "return;")
    (realTerminatorPost ++ realTerminatorCallee.replace "unreachable;" "return;")
  rejects "the callee returns" "the call is to a function that may return" "block3: %__Aborter_recv_0_1" abTypes
    (realStatementsPre ++ realStatementsCallee.replace "unreachable;" "return 1.i256;")
    (realStatementsPost ++ realStatementsCallee.replace "unreachable;" "return 1.i256;")
  rejects "the pair the other way round" "the terminator is not `unreachable`" "block0" ""
    (realTerminatorPost ++ realTerminatorCallee) (realTerminatorPre ++ realTerminatorCallee)

/-! ## The step on objects -/

def secOf (text : String) : HSection :=
  match H.Parse.parseModule text with
  | .ok m => { module := m, entry := "f", symbols := [] }
  | .error e => panic! e

#eval show IO Unit from do
  let (before, after) := (secOf pre, secOf post)
  let h' : H.Object := ⟨after, after⟩
  let fs := before.module.funcs.take 1
  unless checkUpdate h' fs fs && checkUpdate h' fs [] && checkUpdate h' [] fs && checkUpdate h' [] [] do
    fail s!"the step is refused: {repr (whyUpdate h' fs fs)}"
  unless (whyUpdate h' fs fs).isNone do fail "why disagrees"
  -- the callee is read from the section before the pass, put back by name: a callee that returns
  let hb : H.Object := ⟨secOf (post.replace "call %g v1;" "call %h v1;"), secOf (post.replace "call %g v1;" "call %h v1;")⟩
  let fsb := (secOf (pre.replace "call %g v1;" "call %h v1;")).module.funcs.take 1
  if checkUpdate hb fsb [] then fail "a callee that returns: accepted"
  unless whyUpdate hb fsb [] ==
      some ("init", "f: the call is to a function that may return (block0: %h)") do
    fail s!"a callee that returns: {repr (whyUpdate hb fsb [])}"
  let ghost := fs.map ({ · with name := "ghost" })
  if checkUpdate h' ghost [] then fail "a function the object lacks: accepted"
  unless checkUpdate hb [] [] do fail "an empty step reads the object"

end Fe.Sonatina.Stage3.Place.Trim.Tests
