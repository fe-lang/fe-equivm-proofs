import Fe.Sonatina.Stage3.Steps.CleanupCut
import Fe.Sonatina.H.Parse

/-!
# Tests of `CleanupCut` (`Stage3/Steps/CleanupCut.lean`, tip C5)

`CleanupCut.secCheckUpdate S' [f]` on hand-written steps in the IR text syntax: `S'` is the section after the step (the output
`%f` and the callees), `f` the input; each accepted step is accepted by `whySec` too, each refused one refused by both.  `%g`
never returns (it reverts), `%h` returns.

Accepted: a block cut after a call to `%g` (what `Trim` accepts alone); a cut whose block is then merged into its predecessor and
whose former successor, unreachable, removed; the function left as it is.

Refused: a cut after a call to `%h`, which returns (the input is not cut there, so the cleanup refuses the output); a cut with a
changed statement besides (the cleanup refuses); two functions of one name; a function the section after the step lacks.  `Trim`'s
own conjunct cannot refuse `cutAll`'s plan (each cut block ends in the first call to a function that never returns, with the
input's statements before it).
-/

namespace Fe.Sonatina.Stage3.Place.CleanupCut.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

def callees : String := "
func private %g(v0.i256) {
    block0:
        evm_revert 0.i256 0.i256;
}

func private %h(v0.i256) {
    block0:
        return;
}
"

def readMod (text : String) : HModule :=
  match H.Parse.parseModule (hdr ++ text) with
  | .ok m => m
  | .error e => panic! e

def fn (text : String) : HFunc := ((readMod text).funcs.head?).getD default

def run (pre post : String) (extra : List HFunc := []) : Bool × Option String :=
  let S' : HSection := ⟨readMod (post ++ callees), "f", []⟩
  let pre := fn pre :: extra
  (secCheckUpdate S' pre, whySec S' pre)

def accepts (pre post : String) : Bool :=
  match run pre post with
  | (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def rejects (why pre post : String) (extra : List HFunc := []) : Bool :=
  match run pre post extra with
  | (false, some w) => (w.splitOn why).length > 1 || dbgTrace s!"expected {repr why}, got {repr w}" fun _ => false
  | r => dbgTrace s!"expected {repr why}, got {repr r}" fun _ => false

/-! ## Accepted -/

def cutIn : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        call %g v1;
        return v1;
}
"

def cutOut : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        call %g v1;
        unreachable;
}
"

#guard accepts cutIn cutOut

/-- The call's block is merged into its predecessor after the cut, and its former successor, now unreachable, is removed. -/
def mergeIn : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        jump block1;

    block1:
        call %g v1;
        jump block2;

    block2:
        v2.i256 = add v1 2.i256;
        return v2;
}
"

#guard accepts mergeIn cutOut

#guard accepts cutIn cutIn

/-! ## Refused -/

def returnsIn : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        call %h v1;
        return v1;
}
"

def returnsOut : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        call %h v1;
        unreachable;
}
"

#guard rejects "after the cut" returnsIn returnsOut

def changedOut : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 2.i256;
        call %g v1;
        unreachable;
}
"

#guard rejects "after the cut" cutIn changedOut

#guard rejects "two functions of the step have one name" cutIn cutOut [fn cutIn]

/-- A function of the step the section after it lacks. -/
def otherIn : String := "
func private %k(v0.i256) {
    block0:
        return;
}
"

#guard rejects "not in the object after the step" cutIn cutOut [fn otherIn]

end Fe.Sonatina.Stage3.Place.CleanupCut.Tests
