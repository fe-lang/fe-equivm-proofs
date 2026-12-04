import Fe.Sonatina.Stage3.Steps.SigOptSound
import Fe.Sonatina.H.Parse

/-!
# Tests of SigOpt (`s3/sigopt`)

`secCheckUpdate` on hand-written sections in the IR text syntax: a step that drops a parameter, a result lane, or replaces a
parameter by an immediate, each with its callers; and a rejected mutant for each condition of the check.
-/

namespace Fe.Sonatina.Stage3.Place.SigOpt.Tests

open Fe.Sonatina Fe.Sonatina.H

def funcsOf (text : String) : List HFunc :=
  match H.Parse.parseSnapshot text [] with
  | .ok m => m.funcs
  | .error e => panic! e

def secOf (text : String) (entry : String := "main") : HSection :=
  match H.Parse.parseSnapshot text [] with
  | .ok m => { module := m, entry := entry, symbols := [] }
  | .error e => panic! e

/-- The step from `pre` to `post`, which lists the functions `names` as they stood in `pre`. -/
def accepts (pre post : String) (names : List String) : Bool :=
  secCheckUpdate (secOf post) ((funcsOf pre).filter fun f => names.contains f.name)

def rejects (pre post : String) (names : List String) : Bool := !accepts pre post names

def sub (text a b : String) : String :=
  if (text.splitOn a).length > 1 then text.replace a b else panic! s!"no `{a}` in the text"

/-! ## `dead_arg_elim` -/

def mainF : String := "
func private %main() {
    block0:
        v0.i256 = call %caller 3.i256;
        return;
}
"

def deadPre : String := mainF ++ "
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

def deadPost : String := mainF ++ "
func private %caller(v0.i256) -> i256 {
    block0:
        v2.i256 = add v0 5.i256;
        v1.i256 = call %callee v0;
        return v1;
}

func private %callee(v0.i256) -> i256 {
    block0:
        v2.i256 = add v0 1.i256;
        return v2;
}
"

-- a parameter nobody reads, a variable and an immediate passed to it
#guard accepts deadPre deadPost ["caller", "callee"]
-- nothing changed
#guard accepts deadPre deadPre []
#guard accepts deadPre deadPre ["caller", "callee"]
-- an immediate dropped
#guard accepts (sub deadPre "call %callee v0 v2" "call %callee v0 9.i256") (sub deadPost "call %callee v0" "call %callee v0")
  ["caller", "callee"]
-- a callee that calls itself, with its dropped argument
def recPre : String := mainF ++ "
func private %caller(v0.i256) -> i256 {
    block0:
        v1.i256 = call %callee v0 v0;
        return v1;
}

func private %callee(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = lt v0 1.i256;
        br v2 block1 block2;

    block1:
        return v0;

    block2:
        v3.i256 = sub v0 1.i256;
        v4.i256 = call %callee v3 v1;
        return v4;
}
"
def recPost : String := mainF ++ "
func private %caller(v0.i256) -> i256 {
    block0:
        v1.i256 = call %callee v0;
        return v1;
}

func private %callee(v0.i256) -> i256 {
    block0:
        v2.i1 = lt v0 1.i256;
        br v2 block1 block2;

    block1:
        return v0;

    block2:
        v3.i256 = sub v0 1.i256;
        v4.i256 = call %callee v3;
        return v4;
}
"
#guard accepts recPre recPost ["caller", "callee"]

-- rejected: the output still reads the dropped parameter
#guard rejects deadPre (sub deadPost "add v0 1.i256" "add v0 v1") ["caller", "callee"]
-- rejected: a caller still passes the dropped argument
#guard rejects deadPre (sub deadPost "call %callee v0;" "call %callee v0 v2;") ["caller", "callee"]
-- rejected: the callee keeps its parameters, a caller drops an argument
#guard rejects deadPre (sub deadPost "%callee(v0.i256)" "%callee(v0.i256, v1.i256)") ["caller", "callee"]
-- rejected: a caller that the step does not list (it still passes two arguments)
#guard rejects deadPre (sub deadPost "call %callee v0;" "call %callee v0 v2;") ["callee"]
-- rejected: a dropped argument of another type than the parameter
#guard rejects (sub deadPre "v2.i256 = add v0 5.i256" "v2.i1 = lt v0 5.i256") (sub deadPost "v2.i256 = add v0 5.i256" "v2.i1 = lt v0 5.i256")
  ["caller", "callee"]
-- rejected: another statement of the callee changed
#guard rejects deadPre (sub deadPost "add v0 1.i256" "add v0 2.i256") ["caller", "callee"]
-- rejected: the entry function changes its signature
#guard !secCheckUpdate (secOf deadPost "callee") ((funcsOf deadPre).filter fun f => ["caller", "callee"].contains f.name)
-- rejected: the input is not in SSA form (v2 is used before it is defined)
#guard rejects (sub deadPre "v2.i256 = add v0 5.i256;\n        v1.i256 = call %callee v0 v2;"
    "v1.i256 = call %callee v0 v2;\n        v2.i256 = add v0 5.i256;")
  (sub deadPost "v2.i256 = add v0 5.i256;\n        v1.i256 = call %callee v0;"
    "v1.i256 = call %callee v0;\n        v2.i256 = add v0 5.i256;") ["caller", "callee"]

/-! ## `dead_ret_elim` -/

def retPre : String := mainF ++ "
func private %caller(v0.i256) -> i256 {
    block0:
        (v1.i256, v3.i256) = call %callee v0;
        return v1;
}

func private %callee(v0.i256) -> (i256, i256) {
    block0:
        v2.i256 = add v0 1.i256;
        return v2 7.i256;
}
"

def retPost : String := mainF ++ "
func private %caller(v0.i256) -> i256 {
    block0:
        v1.i256 = call %callee v0;
        return v1;
}

func private %callee(v0.i256) -> i256 {
    block0:
        v2.i256 = add v0 1.i256;
        return v2;
}
"

#guard accepts retPre retPost ["caller", "callee"]
-- rejected: the caller still reads the dropped result
#guard rejects (sub retPre "return v1" "return v3") (sub retPost "return v1" "return v3") ["caller", "callee"]
-- rejected: the callee still returns two values, a caller binds one
#guard rejects retPre (sub retPost "-> i256 {\n    block0:\n        v2" "-> (i256, i256) {\n    block0:\n        v2") ["caller", "callee"]
-- rejected: the callee returns another value in the kept lane
#guard rejects retPre (sub retPost "return v2" "return v0") ["caller", "callee"]
-- rejected: the dropped result is bound at another type than the lane's
#guard rejects (sub retPre "v3.i256" "v3.i1") (sub retPost "v1.i256" "v1.i256") ["caller", "callee"]

/-! ## `uniform_const_arg` -/

def uniPre : String := mainF ++ "
func private %caller(v0.i256) -> i256 {
    block0:
        v1.i256 = call %callee v0 7.i256;
        return v1;
}

func private %other(v0.i256) -> i256 {
    block0:
        v1.i256 = call %callee v0 7.i256;
        return v1;
}

func private %callee(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = add v0 v1;
        return v2;
}
"

-- the body uses the immediate; the signature is the same
def uniPost : String := sub uniPre "add v0 v1" "add v0 7.i256"

#guard accepts uniPre uniPost ["callee"]
-- rejected: a caller passes another immediate
#guard rejects (sub uniPre "call %callee v0 7.i256;\n        return v1;\n}\n\nfunc private %callee" "call %callee v0 8.i256;\n        return v1;\n}\n\nfunc private %callee")
  (sub (sub uniPre "call %callee v0 7.i256;\n        return v1;\n}\n\nfunc private %callee" "call %callee v0 8.i256;\n        return v1;\n}\n\nfunc private %callee") "add v0 v1" "add v0 7.i256") ["callee"]
-- rejected: the body uses another immediate
#guard rejects uniPre (sub uniPre "add v0 v1" "add v0 8.i256") ["callee"]
-- rejected: the body uses a variable that the immediate does not replace
#guard rejects uniPre (sub uniPre "add v0 v1" "add v0 v0") ["callee"]

/-! ## `forwarded_ret_elim` -/

def fwdPre : String := mainF ++ "
func private %caller(v0.i256) -> i256 {
    block0:
        v4.i256 = add v0 1.i256;
        (v1.i256, v3.i256) = call %callee v4;
        v5.i256 = add v3 v1;
        return v5;
}

func private %callee(v0.i256) -> (i256, i256) {
    block0:
        v2.i256 = add v0 1.i256;
        return v2 v0;
}
"

def fwdPost : String := mainF ++ "
func private %caller(v0.i256) -> i256 {
    block0:
        v4.i256 = add v0 1.i256;
        v1.i256 = call %callee v4;
        v5.i256 = add v4 v1;
        return v5;
}

func private %callee(v0.i256) -> i256 {
    block0:
        v2.i256 = add v0 1.i256;
        return v2;
}
"

-- the caller uses its own argument, a variable defined in its body, where it used the forwarded result
#guard accepts fwdPre fwdPost ["caller", "callee"]
-- an immediate argument
#guard accepts (sub fwdPre "call %callee v4" "call %callee 3.i256") (sub fwdPost "v4.i256 = add v0 1.i256;\n        v1.i256 = call %callee v4;\n        v5.i256 = add v4 v1;"
    "v4.i256 = add v0 1.i256;\n        v1.i256 = call %callee 3.i256;\n        v5.i256 = add 3.i256 v1;") ["caller", "callee"]
-- rejected: the caller still reads the forwarded result
#guard rejects fwdPre (sub fwdPost "add v4 v1" "add v3 v1") ["caller", "callee"]
-- rejected: the caller uses another value than its argument
#guard rejects fwdPre (sub fwdPost "add v4 v1" "add v0 v1") ["caller", "callee"]
-- rejected: the callee returns something else than the parameter in the lane
#guard rejects (sub fwdPre "return v2 v0" "return v2 v2") (sub fwdPost "add v4 v1" "add v4 v1") ["caller", "callee"]
-- rejected: the callee returns the parameter on one path only
def fwdPre2 : String := mainF ++ "
func private %caller(v0.i256) -> i256 {
    block0:
        v4.i256 = add v0 1.i256;
        (v1.i256, v3.i256) = call %callee v4;
        v5.i256 = add v3 v1;
        return v5;
}

func private %callee(v0.i256) -> (i256, i256) {
    block0:
        v2.i256 = add v0 1.i256;
        v7.i1 = lt v0 2.i256;
        br v7 block1 block2;

    block1:
        return v2 v0;

    block2:
        return v2 5.i256;
}
"

def fwdPost2 : String := mainF ++ "
func private %caller(v0.i256) -> i256 {
    block0:
        v4.i256 = add v0 1.i256;
        v1.i256 = call %callee v4;
        v5.i256 = add v4 v1;
        return v5;
}

func private %callee(v0.i256) -> i256 {
    block0:
        v2.i256 = add v0 1.i256;
        v7.i1 = lt v0 2.i256;
        br v7 block1 block2;

    block1:
        return v2;

    block2:
        return v2;
}
"

#guard rejects fwdPre2 fwdPost2 ["caller", "callee"]
-- the same with the forwarded lane dropped, not forwarded: the caller keeps its use of the result
#guard accepts fwdPre2 (sub fwdPost2 "add v4 v1" "add v3 v1") ["caller", "callee"] == false

/-! ## Objects, diagnostics -/

def obj (text : String) : H.Object := ⟨secOf text, secOf text⟩

#guard checkUpdate (obj deadPost) ((funcsOf deadPre).filter fun f => ["caller", "callee"].contains f.name) []
#guard !checkUpdate (obj deadPost) ((funcsOf deadPre).filter fun f => ["callee"].contains f.name) []
#guard (whySec (secOf deadPost) ((funcsOf deadPre).filter fun f => ["caller", "callee"].contains f.name)).isNone
#guard (whySec (secOf (sub deadPost "add v0 1.i256" "add v0 v1"))
  ((funcsOf deadPre).filter fun f => ["caller", "callee"].contains f.name)).isSome

end Fe.Sonatina.Stage3.Place.SigOpt.Tests
