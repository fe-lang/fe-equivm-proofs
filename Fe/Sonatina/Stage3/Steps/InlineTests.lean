import Fe.Sonatina.Stage3.Steps.ModOpt
import Fe.Sonatina.H.Parse

/-!
# Tests of the inliner's checker (`s4/inline`)

`ModOpt.check U M mo` on hand-built records of an `inline` pass between hand-written modules (entries `main`), with
`ModOpt.why` agreeing on each verdict.  The expected caller after each site is written out by hand from the rebuild rule.

- Accepted: a full site with one return; a callee that never returns (the continuation deleted); a callee with two
  returns (result phis); a callee that ignores its parameter, the argument bound; the callee dropped by the following
  `dead_func_elim`, moved into the inline pass; two sites in one caller, in order.  Stable results: a callee that returns
  its parameter, the argument an immediate or a value of the caller (also a phi of a loop the call is in, rebound on each
  turn); a callee that returns an immediate.  The simple shapes: `remove`, `splice`, `splice_term`.
- Refused, one per side condition: S1 (not a call of the callee), S2 (the callee not in SSA form), S3 (arity), S4 (an
  argument of another type), S5 (copied values not fresh), S6 (a returned value, parameter or immediate of another
  type), S7 (a result that is not the copy, or not the argument), S8 (a result defined twice: the caller not in SSA
  form), S9 (a stable result standing for a value not in scope at the call, in an unreachable block), S10 (a trivial
  phi in a successor), S11 (an argument not bound at the call: the counterexample of `s4/inline/HANDOFF.md`, refused
  with the argument named).  Simple shapes: a `remove` whose callee is not a return alone, a `splice` of a callee of two
  blocks, a `splice_term` whose call's block has a successor, a `splice` whose result is not the copy (its full form
  refuses).  Also: a caller the pass does not list, a dropped function still in `M`, sites in the wrong order.
-/

namespace Fe.Sonatina.Stage3.Place.Inline.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.Group Fe.Sonatina.Stage3.Place.ModOpt
open OptFacts (IdRun InlineSite InlineShape)

def modOf (text : String) : HModule :=
  match H.Parse.parseSnapshot text [] with
  | .ok m => m
  | .error e => panic! e

/-- The handover module of a text, both entries `main`. -/
def hov (text : String) : Select.Handover := ⟨modOf text, "main", "main"⟩

/-- The functions of `text` named in `names`, as they stand there. -/
def funcsOf (text : String) (names : List String) : List HFunc :=
  (modOf text).funcs.filter fun f => names.contains f.name

/-- An `inline` pass: the callers `callers` and the dropped functions `dropped` as they stand in `pre`, and the sites. -/
def inlinePass (pre : String) (callers : List String) (sites : List InlineSite) (dropped : List String := []) : Pass :=
  let fs := funcsOf pre callers
  let ds := funcsOf pre dropped
  ⟨"inline", .step ⟨[⟨"inline", ⟨fs, fs⟩, { sites }⟩], ⟨ds, ds⟩, ⟨[], []⟩⟩⟩

/-- A pass that changed nothing. -/
def emptyPass (name : String) : Pass := ⟨name, .step ⟨[], ⟨[], []⟩, ⟨[], []⟩⟩⟩

def run (U M : Select.Handover) (mo : Rec) : Bool × Option (Nat × String × String × String) :=
  (ModOpt.check U M mo [] [], ModOpt.why U M mo [] [])

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def expect (what : String) (b : Bool) : IO Unit := unless b do throw (IO.userError what)

def accepted (what : String) (U M : Select.Handover) (mo : Rec) : IO Unit :=
  match run U M mo with
  | (true, none) => pure ()
  | r => throw (IO.userError s!"{what}: expected accepted, got {repr r}")

/-- Refused by the pass `i` named `name`, with a reason that contains `sub`. -/
def refused (what : String) (U M : Select.Handover) (mo : Rec) (i : Nat) (name sub : String) : IO Unit :=
  match run U M mo with
  | (false, some (i', name', _, r)) => expect s!"{what}: the pass {i'} {name'}: {r}" (i' == i && name' == name && has r sub)
  | r => throw (IO.userError s!"{what}: expected refused, got {repr r}")

def sub (text a b : String) : String :=
  if has text a then text.replace a b else panic! s!"no `{a}` in the text"

/-! ## One return -/

def gF : String := "
func private %g(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        return v1;
}
"

def u1 : String := "
func private %main() {
    block0:
        v0.i256 = call %g 3.i256;
        v1.i256 = add v0 v0;
        return;
}
" ++ gF

def m1 : String := "
func private %main() {
    block0:
        jump block2;

    block2:
        v2.i256 = add 3.i256 1.i256;
        jump block1;

    block1:
        v1.i256 = add v2 v2;
        return;
}
" ++ gF

def site1 : InlineSite :=
  { caller := "main", callee := "g", block := 0, index := 0, shape := .full, blocks := [⟨0, 2, 1⟩],
    values := [⟨1, 2, 1⟩], cont := some 1, returns := [0], results := [.var 2] }

/-! ## A callee that never returns -/

def failF : String := "
func private %fail() {
    block0:
        evm_revert_word 1.i32 2.i256;
}
"

def u2 : String := "
func private %main(v0.i1) {
    block0:
        br v0 block1 block2;

    block1:
        call %fail;
        unreachable;

    block2:
        return;
}
" ++ failF

def m2 : String := "
func private %main(v0.i1) {
    block0:
        br v0 block1 block2;

    block1:
        jump block4;

    block4:
        evm_revert_word 1.i32 2.i256;

    block2:
        return;
}
" ++ failF

def site2 : InlineSite :=
  { caller := "main", callee := "fail", block := 1, index := 0, shape := .full, blocks := [⟨0, 4, 1⟩], values := [],
    cont := none, returns := [], results := [] }

/-! ## Two returns -/

def twoF : String := "
func inline(always) private %two(v0.i256) -> (i256, i256) {
    block0:
        v1.i1 = lt v0 10.i256;
        br v1 block1 block2;

    block1:
        return (v0, 1.i256);

    block2:
        v2.i256 = add v0 1.i256;
        return (v2, 2.i256);
}
"

def u3 : String := "
func private %main(v0.i256) -> i256 {
    block0:
        (v1.i256, v2.i256) = call %two v0;
        v3.i256 = add v1 v2;
        return v3;
}
" ++ twoF

def m3 : String := "
func private %main(v0.i256) -> i256 {
    block0:
        jump block2;

    block2:
        v5.i1 = lt v0 10.i256;
        br v5 block3 block4;

    block3:
        jump block1;

    block4:
        v7.i256 = add v0 1.i256;
        jump block1;

    block1:
        v10.i256 = phi (1.i256 block3) (2.i256 block4);
        v9.i256 = phi (v0 block3) (v7 block4);
        v3.i256 = add v9 v10;
        return v3;
}
" ++ twoF

def site3 : InlineSite :=
  { caller := "main", callee := "two", block := 0, index := 0, shape := .full, blocks := [⟨0, 2, 3⟩],
    values := [⟨1, 5, 1⟩, ⟨2, 7, 1⟩], cont := some 1, returns := [1, 2], results := [.var 9, .var 10] }

/-! ## A callee that ignores its parameter, the argument bound -/

def kF : String := "
func private %k(v0.i256) -> i256 {
    block0:
        v1.i256 = add 1.i256 1.i256;
        return v1;
}
"

def u4 : String := "
func private %main(v0.i1) {
    block0:
        v4.i256 = add 2.i256 2.i256;
        br v0 block1 block2;

    block1:
        v2.i256 = add 1.i256 1.i256;
        jump block2;

    block2:
        v3.i256 = call %k v4;
        return;
}
" ++ kF

def m4 : String := "
func private %main(v0.i1) {
    block0:
        v4.i256 = add 2.i256 2.i256;
        br v0 block1 block2;

    block1:
        v2.i256 = add 1.i256 1.i256;
        jump block2;

    block2:
        jump block4;

    block4:
        v5.i256 = add 1.i256 1.i256;
        jump block3;

    block3:
        return;
}
" ++ kF

def site4 : InlineSite :=
  { caller := "main", callee := "k", block := 2, index := 0, shape := .full, blocks := [⟨0, 4, 1⟩],
    values := [⟨1, 5, 1⟩], cont := some 3, returns := [0], results := [.var 5] }

/-! ## The S11 counterexample: the argument is not bound on the path through block 0 alone -/

def u11 : String := sub u4 "call %k v4" "call %k v2"

def m11 : String := m4

/-! ## A trivial phi in a successor of the call's block -/

def u10 : String := "
func private %main(v0.i1) {
    block0:
        v1.i256 = call %g 3.i256;
        jump block1;

    block1:
        v2.i256 = phi (v1 block0) (v2 block1);
        br v0 block1 block2;

    block2:
        return;
}
" ++ gF

def site10 : InlineSite :=
  { caller := "main", callee := "g", block := 0, index := 0, shape := .full, blocks := [⟨0, 4, 1⟩],
    values := [⟨1, 3, 1⟩], cont := some 3, returns := [0], results := [.var 3] }

/-! ## Two sites in one caller -/

def u6 : String := "
func private %main() {
    block0:
        v0.i256 = call %g 3.i256;
        v1.i256 = call %g v0;
        return;
}
" ++ gF

/-- After the first site. -/
def mid6 : String := "
func private %main() {
    block0:
        jump block2;

    block2:
        v2.i256 = add 3.i256 1.i256;
        jump block1;

    block1:
        v1.i256 = call %g v2;
        return;
}
" ++ gF

def m6 : String := "
func private %main() {
    block0:
        jump block2;

    block2:
        v2.i256 = add 3.i256 1.i256;
        jump block1;

    block1:
        jump block4;

    block4:
        v3.i256 = add v2 1.i256;
        jump block3;

    block3:
        return;
}
" ++ gF

def site6a : InlineSite := { site1 with }
def site6b : InlineSite :=
  { caller := "main", callee := "g", block := 1, index := 0, shape := .full, blocks := [⟨0, 4, 1⟩],
    values := [⟨1, 3, 1⟩], cont := some 3, returns := [0], results := [.var 3] }

/-! ## Stable results -/

/-- A callee that returns its parameter. -/
def idF : String := "
func private %g(v0.i256) -> i256 {
    block0:
        return v0;
}
"

/-- The argument an immediate. -/
def u20 : String := sub u1 gF idF

def m20 : String := "
func private %main() {
    block0:
        jump block2;

    block2:
        jump block1;

    block1:
        v1.i256 = add 3.i256 3.i256;
        return;
}
" ++ idF

def site20 : InlineSite := { site1 with values := [], results := [.imm 256 3] }

/-- The argument a value of the caller. -/
def u21 : String := "
func private %main(v0.i256) {
    block0:
        v1.i256 = call %g v0;
        v2.i256 = add v1 v1;
        return;
}
" ++ idF

def m21 : String := "
func private %main(v0.i256) {
    block0:
        jump block2;

    block2:
        jump block1;

    block1:
        v2.i256 = add v0 v0;
        return;
}
" ++ idF

def site21 : InlineSite := { site1 with values := [], results := [.var 0] }

/-- The argument a phi of the loop the call is in: rebound on each turn, before the call. -/
def u22 : String := "
func private %main(v0.i256, v9.i1) {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (v0 block0) (v3 block1);
        v2.i256 = call %g v1;
        v3.i256 = add v2 1.i256;
        br v9 block1 block2;

    block2:
        return;
}
" ++ idF

def m22 : String := "
func private %main(v0.i256, v9.i1) {
    block0:
        jump block1;

    block1:
        v1.i256 = phi (v0 block0) (v3 block3);
        jump block4;

    block4:
        jump block3;

    block3:
        v3.i256 = add v1 1.i256;
        br v9 block1 block2;

    block2:
        return;
}
" ++ idF

def site22 : InlineSite :=
  { caller := "main", callee := "g", block := 1, index := 1, shape := .full, blocks := [⟨0, 4, 1⟩],
    values := [], cont := some 3, returns := [0], results := [.var 1] }

/-- A callee that returns an immediate. -/
def sevenF : String := "
func private %g(v0.i256) -> i256 {
    block0:
        return 7.i256;
}
"

def u23 : String := sub u21 idF sevenF

def m23 : String := sub (sub m21 idF sevenF) "add v0 v0" "add 7.i256 7.i256"

def site23 : InlineSite := { site21 with results := [.imm 256 7] }

/-- The call in an unreachable block, its argument defined in another block: not in scope at the call. -/
def u24 : String := "
func private %main(v0.i256) {
    block0:
        v1.i256 = add v0 1.i256;
        return;

    block1:
        v2.i256 = call %g v1;
        v3.i256 = add v2 v2;
        return;
}
" ++ idF

def site24 : InlineSite :=
  { caller := "main", callee := "g", block := 1, index := 0, shape := .full, blocks := [⟨0, 3, 1⟩],
    values := [], cont := some 2, returns := [0], results := [.var 1] }

/-! ## The simple shapes -/

/-- `remove`: the callee is a `return` of its parameter. -/
def u30 : String := u21

def m30 : String := "
func private %main(v0.i256) {
    block0:
        v2.i256 = add v0 v0;
        return;
}
" ++ idF

def site30 : InlineSite :=
  { caller := "main", callee := "g", block := 0, index := 0, shape := .remove, blocks := [], values := [],
    cont := none, returns := [], results := [.var 0] }

/-- `splice`: the callee's statement in place of the call. -/
def spF : String := "
func private %g(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        return v1;
}
"

def u31 : String := sub u21 idF spF

def m31 : String := "
func private %main(v0.i256) {
    block0:
        v3.i256 = add v0 1.i256;
        v2.i256 = add v3 v3;
        return;
}
" ++ spF

def site31 : InlineSite :=
  { caller := "main", callee := "g", block := 0, index := 0, shape := .splice, blocks := [], values := [⟨1, 3, 1⟩],
    cont := none, returns := [], results := [.var 3] }

/-- `splice_term`: the callee's exit in place of the call and the rest of the block. -/
def exF : String := "
func private %t(v0.i256) {
    block0:
        evm_revert_word 1.i32 v0;
}
"

def u32 : String := "
func private %main(v0.i256) {
    block0:
        call %t v0;
        return;
}
" ++ exF

def m32 : String := "
func private %main(v0.i256) {
    block0:
        evm_revert_word 1.i32 v0;
}
" ++ exF

def site32 : InlineSite :=
  { caller := "main", callee := "t", block := 0, index := 0, shape := .spliceTerm, blocks := [], values := [],
    cont := none, returns := [], results := [] }

/-! ## Accepted -/

#eval show IO Unit from do
  accepted "one return" (hov u1) (hov m1) [emptyPass "fold_fresh", inlinePass u1 ["main"] [site1]]
  accepted "a callee that never returns" (hov u2) (hov m2) [inlinePass u2 ["main"] [site2]]
  accepted "two returns" (hov u3) (hov m3) [inlinePass u3 ["main"] [site3]]
  accepted "a callee that ignores its bound argument" (hov u4) (hov m4) [inlinePass u4 ["main"] [site4]]
  -- the callee dropped after the round: listed as dropped by the inline pass; `dead_func_elim` records nothing
  accepted "the callee dropped by dead_func_elim" (hov u1) (hov (sub m1 gF ""))
    [inlinePass u1 ["main"] [site1] ["g"], emptyPass "dead_func_elim"]
  accepted "two sites in one caller" (hov u6) (hov m6) [inlinePass u6 ["main"] [site6a, site6b]]
  accepted "a stable result: an immediate argument" (hov u20) (hov m20) [inlinePass u20 ["main"] [site20]]
  accepted "a stable result: a value of the caller" (hov u21) (hov m21) [inlinePass u21 ["main"] [site21]]
  accepted "a stable result: a phi of the loop" (hov u22) (hov m22) [inlinePass u22 ["main"] [site22]]
  accepted "a stable result: an immediate returned" (hov u23) (hov m23) [inlinePass u23 ["main"] [site23]]
  accepted "remove" (hov u30) (hov m30) [inlinePass u30 ["main"] [site30]]
  accepted "splice" (hov u31) (hov m31) [inlinePass u31 ["main"] [site31]]
  accepted "splice_term" (hov u32) (hov m32) [inlinePass u32 ["main"] [site32]]

/-! ## Refused, one per side condition -/

#eval show IO Unit from do
  refused "S1: the line is not a call of the callee" (hov u1) (hov m1)
    [inlinePass u1 ["main"] [{ site1 with index := 1 }]] 0 "inline" "is not a call"
  refused "S1: another callee" (hov (u1 ++ sub gF "%g(" "%h(")) (hov (m1 ++ sub gF "%g(" "%h("))
    [inlinePass (u1 ++ sub gF "%g(" "%h(") ["main"] [{ site1 with callee := "h" }]] 0 "inline" "calls g, not h"
  refused "S2: the callee is not in SSA form" (hov (sub u1 "add v0 1.i256" "add v4 1.i256"))
    (hov (sub m1 "add v0 1.i256" "add v4 1.i256"))
    [inlinePass (sub u1 "add v0 1.i256" "add v4 1.i256") ["main"] [site1]] 0 "inline" "g is not in strict SSA form"
  refused "S3: arity" (hov (sub u1 "call %g 3.i256" "call %g 3.i256 4.i256")) (hov m1)
    [inlinePass (sub u1 "call %g 3.i256" "call %g 3.i256 4.i256") ["main"] [site1]] 0 "inline"
    "passes 2 arguments, g takes 1"
  refused "S4: an argument of another type" (hov (sub u1 "call %g 3.i256" "call %g 3.i8")) (hov m1)
    [inlinePass (sub u1 "call %g 3.i256" "call %g 3.i8") ["main"] [site1]] 0 "inline" "does not fit the parameter v0"
  refused "S5: copied values not fresh" (hov u1) (hov m1)
    [inlinePass u1 ["main"] [{ site1 with values := [⟨1, 1, 1⟩] }]] 0 "inline" "copied values are not fresh"
  refused "S5: copied blocks not fresh" (hov u1) (hov m1)
    [inlinePass u1 ["main"] [{ site1 with blocks := [⟨0, 0, 1⟩] }]] 0 "inline" "copied blocks are not fresh"
  refused "S6: a returned value of another type" (hov (sub u1 "v1.i256 = add v0 1.i256" "v1.i8 = trunc v0 i8"))
    (hov (sub m1 "v1.i256 = add v0 1.i256" "v1.i8 = trunc v0 i8")) [inlinePass (sub u1 "v1.i256 = add v0 1.i256" "v1.i8 = trunc v0 i8") ["main"] [site1]] 0 "inline"
    "is not of the type of the result"
  refused "S6: a returned parameter of another type" (hov (sub (sub u21 "-> i256" "-> i8") "v1.i256 = call" "v1.i8 = call"))
    (hov m21) [inlinePass (sub (sub u21 "-> i256" "-> i8") "v1.i256 = call" "v1.i8 = call") ["main"] [site21]] 0
    "inline" "is not of the type of the result"
  refused "S6: a returned immediate of another type" (hov (sub (sub u23 "-> i256" "-> i8") "v1.i256 = call" "v1.i8 = call"))
    (hov m23) [inlinePass (sub (sub u23 "-> i256" "-> i8") "v1.i256 = call" "v1.i8 = call") ["main"] [site23]] 0
    "inline" "is not of the type of the result"
  refused "S7: a result that is not the copy" (hov u1) (hov m1)
    [inlinePass u1 ["main"] [{ site1 with results := [.var 3] }]] 0 "inline" "stands for"
  refused "S7: a stable result that is not the argument" (hov u21) (hov m21)
    [inlinePass u21 ["main"] [{ site21 with results := [.imm 256 3] }]] 0 "inline" "stands for"
  refused "S8: a result defined twice" (hov (sub u1 "v1.i256 = add v0 v0" "v0.i256 = add 1.i256 1.i256"))
    (hov m1) [inlinePass (sub u1 "v1.i256 = add v0 v0" "v0.i256 = add 1.i256 1.i256") ["main"] [site1]] 0 "inline"
    "main is not in strict SSA form"
  refused "S9: a stable result standing for a value not in scope at the call" (hov u24) (hov u24)
    [inlinePass u24 ["main"] [site24]] 0 "inline" "v1, which is not in scope at the call (S9)"
  refused "S10: a trivial phi in a successor of the call's block" (hov u10) (hov m1)
    [inlinePass u10 ["main"] [site10]] 0 "inline" "block1 has a trivial phi"
  refused "S11: an argument not bound at the call" (hov u11) (hov m11) [inlinePass u11 ["main"] [site4]] 0 "inline"
    "the argument v2 of the call is not bound at the call"

/-! ## Refused: the simple shapes -/

#eval show IO Unit from do
  refused "remove: the callee is not a return alone" (hov u31) (hov m31)
    [inlinePass u31 ["main"] [{ site31 with shape := .remove }]] 0 "inline" "is not a return alone"
  refused "splice: the callee is not one block" (hov (sub u31 "        v1.i256 = add v0 1.i256;\n        return v1;"
      "        jump block1;\n\n    block1:\n        return v0;"))
    (hov (sub m31 "        v1.i256 = add v0 1.i256;\n        return v1;" "        jump block1;\n\n    block1:\n        return v0;"))
    [inlinePass (sub u31 "        v1.i256 = add v0 1.i256;\n        return v1;"
      "        jump block1;\n\n    block1:\n        return v0;") ["main"] [site31]] 0 "inline" "is not one block"
  refused "splice_term: the call's block has a successor" (hov (sub u32 "        return;\n}" "        jump block1;\n\n    block1:\n        return;\n}"))
    (hov m32) [inlinePass (sub u32 "        return;\n}" "        jump block1;\n\n    block1:\n        return;\n}") ["main"] [site32]]
    0 "inline" "has a successor"
  refused "splice: a result that is not the copy" (hov u31) (hov m31)
    [inlinePass u31 ["main"] [{ site31 with results := [.var 0] }]] 0 "inline" "stands for"

/-! ## Refused by the pass -/

#eval show IO Unit from do
  -- a pass that lists no function counts as empty, whatever its sites (`Group.emptyStep`): accepted without the
  -- checker, so the modules differ at the end (the reader never makes such a pass: `HANDOFF.md`, "For the reader")
  refused "a pass that lists no caller" (hov u1) (hov m1) [inlinePass u1 [] [site1]] 1 "select" "main: not the function"
  refused "a caller the pass does not list" (hov (u1 ++ kF)) (hov (m1 ++ kF)) [inlinePass (u1 ++ kF) ["k"] [site1]] 0
    "inline" "the caller main is not listed"
  refused "a dropped function still in the output" (hov u1) (hov m1) [inlinePass u1 ["main"] [site1] ["g"]] 0 "inline"
    "still in the object"
  refused "the sites in the wrong order" (hov u6) (hov m6) [inlinePass u6 ["main"] [site6b, site6a]] 0 "inline"
    "site 0"
  refused "the replay does not give the output" (hov u1) (hov (sub m1 "add v2 v2" "add v2 1.i256"))
    [inlinePass u1 ["main"] [site1]] 0 "inline" "main: the replay does not give the function after the pass"

end Fe.Sonatina.Stage3.Place.Inline.Tests
