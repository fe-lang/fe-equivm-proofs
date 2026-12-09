import Fe.Sonatina.Stage3.Steps.AggComb
import Fe.Sonatina.Cfg.AdceHTests
import Fe.Sonatina.H.Tests

/-!
# Tests of η and the constant projections of `aggregate_combine` (`Stage3/Steps/AggComb.lean`, `s4/passes`)

`AggComb.checkFunc` on hand-written pairs in the IR text syntax, in the shapes of the recorded steps.

η, accepted: a make of the fields of a parameter, in order, replaced by the parameter (its extracts removed); the same at an array
type; read by a phi the output keeps (the phi's operand changed); the fields read through a class A alias; the fields read through
the field phis of a split (the make of the fields of a phi made of makes).  Refused: the fields in another order, fields of two
aggregates, the aggregate declared at another type than the make's, a make of a type that is no struct or array.

AC-CONST, accepted: a field of a constant struct; an element of a constant array (`const.index`); a field of a field (two loads of
projections, the second of the first).  Refused, each by `whyFunc`: the projection at another index, a projection of another
reference, an extract of an aggregate that is no constant load, an element past the array's length (`ub` to load), a load of a value
that is no projection.
-/

namespace Fe.Sonatina.Stage3.Place.AggComb.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests

def types : List String :=
  ["type @p = {i256, i256};", "type @q = {i256, i256};", "type @r = {@p, i256};",
   "global private const @p $s = {7, 8};", "global private const [i256; 3] $a = [1, 2, 3];",
   "global private const @r $t = {{1, 2}, 3};"]

def reads (text : String) : Bool :=
  match H.Parse.parseModule (hdr types ++ text) with
  | .ok m => !m.funcs.isEmpty
  | .error _ => false

#guard !reads "func nonsense"

def why (pre post : String) : Option String :=
  let (s, g, f) := readMod types pre
  whyFunc s g f (readFn types post).2

def agree (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  checkFunc s g f (readFn types post).2 == (why pre post).isNone

def accepts (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  (reads pre && reads post && checkFunc s g f (readFn types post).2 && agree pre post) ||
    dbgTrace s!"rejected: {repr (why pre post)}" fun _ => false

def rejects (r : String) (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  let w := why pre post
  (reads pre && reads post && !checkFunc s g f (readFn types post).2 && agree pre post && w.any (has · r)) ||
    dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false

/-- The old checkers (`AggAlias`, `AggSplit`) refuse the pair: the shape is new. -/
def oldRefuses (pre post : String) : Bool :=
  let (s, g, f) := readMod types pre
  !(AggAlias.checkFunc s g f (readFn types post).2 || AggSplit.checkFunc s g f (readFn types post).2)

/-! ## η: a make of the fields of a parameter -/

def etaPre (ty : String := "@p") (f0 : String := "v1") (f1 : String := "v2") : String := s!"
func private %main(v0.{ty}, v4.@p) -> {ty} \{
    block0:
        v1.i256 = extract_value v0 0.i256;
        v2.i256 = extract_value v0 1.i256;
        v5.i256 = extract_value v4 1.i256;
        v3.{ty} = agg.make {ty} {f0} {f1};
        return v3;
}
"

def etaPost (ty : String := "@p") (a : String := "v0") : String := s!"
func private %main(v0.{ty}, v4.@p) -> {ty} \{
    block0:
        return {a};
}
"

#guard accepts (etaPre) (etaPost) && oldRefuses (etaPre) (etaPost)
#guard accepts (etaPre "[i256; 2]") (etaPost "[i256; 2]")
-- the fields in another order, fields of two aggregates: no alias, and `v3` is still read
#guard rejects "terminator" (etaPre (f0 := "v2") (f1 := "v1")) (etaPost)
#guard rejects "terminator" (etaPre (f0 := "v1") (f1 := "v5")) (etaPost)
-- the parameter declared at another type than the make's (the same fields, another name)
#guard rejects "a make of the fields" ((etaPre).replace "v3.@p = agg.make @p" "v3.@q = agg.make @q" |>.replace "-> @p" "-> @q")
  ((etaPost).replace "-> @p" "-> @q")
-- a make of a type that is no struct or array
#guard rejects "a make of the fields" (etaPre "i256") (etaPost "i256")

/-! ## η: read by a phi the output keeps -/

def phiPre : String := "
func private %main(v0.@p, v1.@p, v2.i1) -> @p {
    block0:
        br v2 block1 block2;
    block1:
        v3.i256 = extract_value v0 0.i256;
        v4.i256 = extract_value v0 1.i256;
        v5.@p = agg.make @p v3 v4;
        jump block3;
    block2:
        jump block3;
    block3:
        v6.@p = phi (v5 block1) (v1 block2);
        return v6;
}
"

def phiPost : String := "
func private %main(v0.@p, v1.@p, v2.i1) -> @p {
    block0:
        br v2 block1 block2;
    block1:
        jump block3;
    block2:
        jump block3;
    block3:
        v6.@p = phi (v0 block1) (v1 block2);
        return v6;
}
"

#guard accepts phiPre phiPost && oldRefuses phiPre phiPost
-- the phi reads another aggregate than the make's fields
#guard rejects "phi" phiPre (phiPost.replace "phi (v0 block1)" "phi (v1 block1)")

/-! ## η through a class A alias: the fields of a field of a make -/

def nestPre : String := "
func private %main(v0.@p, v1.i256) -> @p {
    block0:
        v3.@r = agg.make @r v0 v1;
        v4.@p = extract_value v3 0.i256;
        v5.i256 = extract_value v4 0.i256;
        v6.i256 = extract_value v4 1.i256;
        v7.@p = agg.make @p v5 v6;
        return v7;
}
"

def nestPost : String := "
func private %main(v0.@p, v1.i256) -> @p {
    block0:
        return v0;
}
"

#guard accepts nestPre nestPost && oldRefuses nestPre nestPost

/-! ## η through the field phis of a split: a make of the fields of a phi of makes (`mandelbrot`'s `iterate`) -/

def splitPre : String := "
func private %main(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = eq v0 0.i256;
        br v2 block1 block2;
    block1:
        v3.@r = agg.make @r v20 v1;
        jump block3;
    block2:
        v4.@r = agg.make @r v21 v0;
        jump block3;
    block3:
        v5.@r = phi (v3 block1) (v4 block2);
        v6.@p = extract_value v5 0.i256;
        v7.i256 = extract_value v6 0.i256;
        v8.@p = extract_value v5 0.i256;
        v9.i256 = extract_value v8 1.i256;
        v10.@p = agg.make @p v7 v9;
        v11.i256 = extract_value v10 0.i256;
        return v11;
}
"

/-- `v20`, `v21`: the makes the fields of the incoming makes are (defined in `block0`). -/
def splitDefs (text : String) : String :=
  text.replace "        br v2 block1 block2;" "        v20.@p = agg.make @p v0 v1;
        v21.@p = agg.make @p v1 v0;
        br v2 block1 block2;"

def splitPost : String := "
func private %main(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = eq v0 0.i256;
        br v2 block1 block2;
    block1:
        v3.@r = agg.make @r v20 v1;
        jump block3;
    block2:
        v4.@r = agg.make @r v21 v0;
        jump block3;
    block3:
        v30.@p = phi (v20 block1) (v21 block2);
        v31.i256 = phi (v1 block1) (v0 block2);
        v32.@r = agg.make @r v30 v31;
        v11.i256 = extract_value v30 0.i256;
        return v11;
}
"

#guard accepts (splitDefs splitPre) (splitDefs splitPost) && oldRefuses (splitDefs splitPre) (splitDefs splitPost)

/-! ## AC-CONST: a field of a constant struct -/

def cPre : String := "
func private %main(v0.@p) -> i256 {
    block0:
        v1.constref<@p> = const.ref $s;
        v2.@p = const.load v1;
        v3.i256 = extract_value v2 1.i256;
        v9.i256 = extract_value v0 1.i256;
        v10.i256 = add v3 v9;
        return v10;
}
"

def cPost (proj : String := "const.proj v1 1.i256") (ld : String := "const.load v4") : String := s!"
func private %main(v0.@p) -> i256 \{
    block0:
        v1.constref<@p> = const.ref $s;
        v2.@p = const.load v1;
        v4.constref<i256> = {proj};
        v3.i256 = {ld};
        v9.i256 = extract_value v0 1.i256;
        v10.i256 = add v3 v9;
        return v10;
}
"

#guard accepts cPre (cPost) && oldRefuses cPre (cPost)
-- the projection at another index; of another reference
#guard rejects "the field of a constant load" cPre (cPost "const.proj v1 0.i256")
#guard rejects "the field of a constant load" (cPre.replace "        v2.@p = const.load v1;"
    "        v2.@p = const.load v1;\n        v8.constref<@p> = const.ref $s;")
  ((cPost "const.proj v8 1.i256").replace "        v2.@p = const.load v1;"
    "        v2.@p = const.load v1;\n        v8.constref<@p> = const.ref $s;")
-- an extract of an aggregate that is no constant load (the parameter's), loaded through a projection
#guard rejects "the field of a constant load" (cPre.replace "v3.i256 = extract_value v2 1.i256" "v3.i256 = extract_value v0 1.i256")
  (cPost)
-- a load of a value that is no projection (the reference itself)
#guard rejects "the field of a constant load" cPre (cPost (ld := "const.load v1"))

/-! ## AC-CONST: an element of a constant array -/

def aPre (j : String) : String := s!"
func private %main() -> i256 \{
    block0:
        v1.constref<[i256; 3]> = const.ref $a;
        v2.[i256; 3] = const.load v1;
        v3.i256 = extract_value v2 {j}.i256;
        return v3;
}
"

def aPost (j : String) : String := s!"
func private %main() -> i256 \{
    block0:
        v1.constref<[i256; 3]> = const.ref $a;
        v2.[i256; 3] = const.load v1;
        v4.constref<i256> = const.index v1 {j}.i256;
        v3.i256 = const.load v4;
        return v3;
}
"

#guard accepts (aPre "2") (aPost "2") && oldRefuses (aPre "2") (aPost "2")
-- past the length: the input's extract is stuck, the output's load `ub`
#guard rejects "the field of a constant load" (aPre "3") (aPost "3")

/-! ## AC-CONST: a field of a field -/

def ffPre : String := "
func private %main() -> i256 {
    block0:
        v1.constref<@r> = const.ref $t;
        v2.@r = const.load v1;
        v3.@p = extract_value v2 0.i256;
        v4.i256 = extract_value v3 1.i256;
        return v4;
}
"

def ffPost : String := "
func private %main() -> i256 {
    block0:
        v1.constref<@r> = const.ref $t;
        v2.@r = const.load v1;
        v5.constref<@p> = const.proj v1 0.i256;
        v3.@p = const.load v5;
        v6.constref<i256> = const.proj v5 1.i256;
        v4.i256 = const.load v6;
        return v4;
}
"

#guard accepts ffPre ffPost && oldRefuses ffPre ffPost
-- the second projection of the reference, not of the first projection
#guard rejects "the field of a constant load" ffPre (ffPost.replace "const.proj v5 1.i256" "const.proj v1 1.i256")

end Fe.Sonatina.Stage3.Place.AggComb.Tests
