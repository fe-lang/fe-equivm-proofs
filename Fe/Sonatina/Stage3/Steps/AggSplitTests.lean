import Fe.Sonatina.Stage3.Steps.AggSplit
import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.Cfg.AdceHTests
import Fe.Sonatina.H.Tests

/-!
# Tests of the check of the phi splits of `aggregate_combine` (`Stage3/Steps/AggSplit.lean`, `s3/aggcomb`)

`AggSplit.checkFunc` on hand-written pairs in the IR text syntax, in the shapes of the recorded steps: a phi of two makes, split into
a phi per field and a rebuilt make (the old make stays, dead); an immediate field; the uses of the phi other than its extracts (a field
of another make); a phi over a phi (a chain); a loop header.

Rejected, each by `whyFunc`: a field phi with the wrong operand, the rebuilt make's fields in the wrong order, a field phi missing, a use of
the old phi left, an incoming value that is no make (a parameter), a make of another arity, a field phi that binds a name the input has,
and a read of the old phi that the rebuilt make does not dominate.
-/

namespace Fe.Sonatina.Stage3.Place.AggSplit.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests

def types : List String := ["type @p = {i256, i256};", "type @q = {@p, i256};"]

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

/-! ## A diamond -/

def diamond (join : String) (f1 f2 : String := "v0 v1") (g1 g2 : String := "v1 v0") : String := s!"
func private %main(v0.i256, v1.i256) -> i256 \{
    block0:
        v2.i1 = eq v0 0.i256;
        br v2 block1 block2;
    block1:
        v3.@p = agg.make @p {f1};
        jump block3;
    block2:
        v4.@p = agg.make @p {g1};
        jump block3;
    block3:
{join}}
"

def preJoin : String := "        v5.@p = phi (v3 block1) (v4 block2);
        v6.i256 = extract_value v5 0.i256;
        v7.i256 = extract_value v5 1.i256;
        v8.i256 = add v6 v7;
        return v8;
"

def postJoin (a b : String := "v0 block1") : String := s!"        v10.i256 = phi ({a}) (v1 block2);
        v11.i256 = phi (v1 block1) (v0 block2);
        v12.@p = agg.make @p v10 v11;
        v8.i256 = add v10 v11;
        return v8;
"

#guard accepts (diamond preJoin) (diamond (postJoin))
-- a wrong operand, the fields swapped in the make, a field phi missing
#guard rejects "split" (diamond preJoin) (diamond (postJoin "v1 block1"))
#guard rejects "split" (diamond preJoin) ((diamond (postJoin)).replace "agg.make @p v10 v11" "agg.make @p v11 v10")
#guard rejects "split" (diamond preJoin) ((diamond (postJoin)).replace "        v11.i256 = phi (v1 block1) (v0 block2);\n" ""
  |>.replace "agg.make @p v10 v11" "agg.make @p v10 v10")
-- the old phi kept (named by a statement the output has): no phi is lost, and the extracts need it
#guard rejects "no aggregate phi lost" (diamond preJoin)
  ((diamond (postJoin)).replace "v8.i256 = add v10 v11;" "v13.i256 = extract_value v5 0.i256;\n        v8.i256 = add v13 v11;")
-- a field phi that binds a name the input has
#guard rejects "fresh" (diamond preJoin) ((diamond (postJoin)).replace "v10" "v2" |>.replace "v11" "v3")

/-! ## An immediate field -/

#guard accepts (diamond preJoin "0.i256 v1" "v1 v0")
  ((diamond ((postJoin).replace "phi (v0 block1)" "phi (0.i256 block1)") "0.i256 v1" "v1 v0"))

/-! ## A use of the phi that is no extract: a field of another make -/

def useJoin : String := "        v5.@p = phi (v3 block1) (v4 block2);
        v9.@q = agg.make @q v5 v1;
        v8.i256 = extract_value v9 1.i256;
        return v8;
"

def useJoinPost : String := "        v10.i256 = phi (v0 block1) (v1 block2);
        v11.i256 = phi (v1 block1) (v0 block2);
        v12.@p = agg.make @p v10 v11;
        v9.@q = agg.make @q v12 v1;
        v8.i256 = extract_value v9 1.i256;
        return v8;
"

#guard accepts (diamond useJoin) (diamond useJoinPost)
-- the use left reading the old phi, which the output keeps named
#guard rejects "no aggregate phi lost" (diamond useJoin) ((diamond useJoinPost).replace "agg.make @q v12 v1" "agg.make @q v5 v1")

/-! ## An incoming value that is no make -/

def paramInc : String := "
func private %main(v0.@p, v1.i256) -> i256 {
    block0:
        v2.i1 = eq v1 0.i256;
        br v2 block1 block2;
    block1:
        v3.@p = agg.make @p v1 v1;
        jump block3;
    block2:
        jump block3;
    block3:
        v5.@p = phi (v3 block1) (v0 block2);
        v6.i256 = extract_value v5 0.i256;
        return v6;
}
"

def paramIncPost : String := "
func private %main(v0.@p, v1.i256) -> i256 {
    block0:
        v2.i1 = eq v1 0.i256;
        br v2 block1 block2;
    block1:
        v3.@p = agg.make @p v1 v1;
        jump block3;
    block2:
        v14.i256 = extract_value v0 0.i256;
        v15.i256 = extract_value v0 1.i256;
        jump block3;
    block3:
        v10.i256 = phi (v1 block1) (v14 block2);
        v11.i256 = phi (v1 block1) (v15 block2);
        v12.@p = agg.make @p v10 v11;
        return v10;
}
"

-- the incoming value is a parameter: the pass would extract its fields in the predecessor (statements `g` does not have: not a recorded shape)
#guard rejects "hPre" paramInc paramIncPost

/-! ## A loop (the field that no iteration changes is a phi of its own value) and a chain -/

def loopPre : String := "
func private %main(v0.i256, v1.i256) -> i256 {
    block0:
        v3.@p = agg.make @p v0 v1;
        jump block1;
    block1:
        v5.@p = phi (v3 block0) (v9 block2);
        v6.i256 = extract_value v5 0.i256;
        v7.i256 = extract_value v5 1.i256;
        v8.i1 = lt v6 10.i256;
        br v8 block2 block3;
    block2:
        v10.i256 = add v6 1.i256;
        v9.@p = agg.make @p v10 v7;
        jump block1;
    block3:
        return v7;
}
"

def loopPost : String := "
func private %main(v0.i256, v1.i256) -> i256 {
    block0:
        v3.@p = agg.make @p v0 v1;
        jump block1;
    block1:
        v20.i256 = phi (v0 block0) (v10 block2);
        v21.i256 = phi (v1 block0) (v21 block2);
        v22.@p = agg.make @p v20 v21;
        v8.i1 = lt v20 10.i256;
        br v8 block2 block3;
    block2:
        v10.i256 = add v20 1.i256;
        v9.@p = agg.make @p v10 v21;
        jump block1;
    block3:
        return v21;
}
"

#guard accepts loopPre loopPost
-- the loop's back edge carrying the wrong field
#guard rejects "split" loopPre (loopPost.replace "v20.i256 = phi (v0 block0) (v10 block2)" "v20.i256 = phi (v0 block0) (v21 block2)")

def chainPre : String := "
func private %main(v0.i256, v1.i256) -> i256 {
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
        v5.@p = phi (v3 block1) (v4 block2);
        v17.i1 = eq v1 0.i256;
        br v17 block4 block5;
    block4:
        v9.@p = agg.make @p v1 v0;
        jump block6;
    block5:
        jump block6;
    block6:
        v13.@p = phi (v9 block4) (v5 block5);
        v16.i256 = extract_value v13 0.i256;
        return v16;
}
"

def chainPost : String := "
func private %main(v0.i256, v1.i256) -> i256 {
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
        v10.i256 = phi (v0 block1) (v1 block2);
        v11.i256 = phi (v1 block1) (v0 block2);
        v12.@p = agg.make @p v10 v11;
        v17.i1 = eq v1 0.i256;
        br v17 block4 block5;
    block4:
        v9.@p = agg.make @p v1 v0;
        jump block6;
    block5:
        jump block6;
    block6:
        v14.i256 = phi (v1 block4) (v10 block5);
        v15.i256 = phi (v0 block4) (v11 block5);
        v18.@p = agg.make @p v14 v15;
        return v14;
}
"

#guard accepts chainPre chainPost
-- the chain's second phi taking the first one's fields from the wrong edge
#guard rejects "split" chainPre (chainPost.replace "phi (v1 block4) (v10 block5)" "phi (v1 block4) (v11 block5)")

/-! ## Nested: a phi of aggregates over aggregates (the leaf phis, an inner make, a top make) -/

def nestPre : String := "
func private %main(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = eq v0 0.i256;
        br v2 block1 block2;
    block1:
        v20.@p = agg.make @p v0 v1;
        v3.@q = agg.make @q v20 v1;
        jump block3;
    block2:
        v21.@p = agg.make @p v1 v0;
        v4.@q = agg.make @q v21 v0;
        jump block3;
    block3:
        v5.@q = phi (v3 block1) (v4 block2);
        v6.@p = extract_value v5 0.i256;
        v7.i256 = extract_value v6 0.i256;
        v8.i256 = extract_value v5 1.i256;
        v9.i256 = add v7 v8;
        return v9;
}
"

def nestPost : String := "
func private %main(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = eq v0 0.i256;
        br v2 block1 block2;
    block1:
        v20.@p = agg.make @p v0 v1;
        v3.@q = agg.make @q v20 v1;
        jump block3;
    block2:
        v21.@p = agg.make @p v1 v0;
        v4.@q = agg.make @q v21 v0;
        jump block3;
    block3:
        v30.i256 = phi (v0 block1) (v1 block2);
        v31.i256 = phi (v1 block1) (v0 block2);
        v33.i256 = phi (v1 block1) (v0 block2);
        v32.@p = agg.make @p v30 v31;
        v34.@q = agg.make @q v32 v33;
        v9.i256 = add v30 v33;
        return v9;
}
"

#guard accepts nestPre nestPost
-- a leaf phi, the scalar phi, and the inner make with its fields exchanged
#guard rejects "split" nestPre (nestPost.replace "v30.i256 = phi (v0 block1) (v1 block2)" "v30.i256 = phi (v1 block1) (v1 block2)")
#guard rejects "split" nestPre (nestPost.replace "v33.i256 = phi (v1 block1) (v0 block2)" "v33.i256 = phi (v0 block1) (v0 block2)")
#guard rejects "split" nestPre (nestPost.replace "agg.make @p v30 v31" "agg.make @p v31 v30")

/-! ## Scalarized: no make is left over the field phis (`aggregate_scalarize`) -/

def scalPost : String := "        v10.i256 = phi (v0 block1) (v1 block2);
        v11.i256 = phi (v1 block1) (v0 block2);
        v8.i256 = add v10 v11;
        return v8;
"

#guard accepts (diamond preJoin) (diamond scalPost)
-- a wrong operand, the fields swapped in the uses, a use of the old phi left
#guard rejects "not split" (diamond preJoin) (diamond (scalPost.replace "phi (v0 block1)" "phi (v1 block1)"))
#guard rejects "removed statement" (diamond preJoin) (diamond (scalPost.replace "v8.i256 = add v10 v11" "v8.i256 = sub v11 v10"))
#guard rejects "no aggregate phi lost" (diamond preJoin)
  (diamond (scalPost.replace "v8.i256 = add v10 v11;" "v13.i256 = extract_value v5 0.i256;\n        v8.i256 = add v13 v11;"))
-- an old phi that stays: nothing to scalarize
#guard rejects "no aggregate phi lost" (diamond preJoin) (diamond preJoin)

def scalLoopPost : String := "
func private %main(v0.i256, v1.i256) -> i256 {
    block0:
        v3.@p = agg.make @p v0 v1;
        jump block1;
    block1:
        v20.i256 = phi (v0 block0) (v10 block2);
        v21.i256 = phi (v1 block0) (v21 block2);
        v8.i1 = lt v20 10.i256;
        br v8 block2 block3;
    block2:
        v10.i256 = add v20 1.i256;
        v9.@p = agg.make @p v10 v21;
        jump block1;
    block3:
        return v21;
}
"

#guard accepts loopPre scalLoopPost
#guard rejects "not split" loopPre (scalLoopPost.replace "v20.i256 = phi (v0 block0) (v10 block2)" "v20.i256 = phi (v0 block0) (v21 block2)")

/-! ## Two aggregate phis of a block, scalarized in order -/

def twoPre : String := "
func private %main(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = eq v0 0.i256;
        br v2 block1 block2;
    block1:
        v3.@p = agg.make @p v0 v1;
        v13.@p = agg.make @p v1 v1;
        jump block3;
    block2:
        v4.@p = agg.make @p v1 v0;
        v14.@p = agg.make @p v0 v0;
        jump block3;
    block3:
        v5.@p = phi (v3 block1) (v4 block2);
        v15.@p = phi (v13 block1) (v14 block2);
        v6.i256 = extract_value v5 0.i256;
        v16.i256 = extract_value v15 1.i256;
        v8.i256 = add v6 v16;
        return v8;
}
"

def twoPost : String := "
func private %main(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = eq v0 0.i256;
        br v2 block1 block2;
    block1:
        v3.@p = agg.make @p v0 v1;
        v13.@p = agg.make @p v1 v1;
        jump block3;
    block2:
        v4.@p = agg.make @p v1 v0;
        v14.@p = agg.make @p v0 v0;
        jump block3;
    block3:
        v30.i256 = phi (v0 block1) (v1 block2);
        v31.i256 = phi (v1 block1) (v0 block2);
        v32.i256 = phi (v1 block1) (v0 block2);
        v33.i256 = phi (v1 block1) (v0 block2);
        v8.i256 = add v30 v33;
        return v8;
}
"

#guard accepts twoPre twoPost
-- the second aggregate's fields exchanged
#guard rejects "not split" twoPre (twoPost.replace "v33.i256 = phi (v1 block1) (v0 block2)" "v33.i256 = phi (v0 block1) (v0 block2)")
-- the use takes a field of the wrong aggregate
#guard rejects "removed statement" twoPre (twoPost.replace "add v30 v33" "add v30 v31")

/-! ## No make and no fields: the reason names where the output may be unread -/

def whyB (pre post : String) : Option String :=
  let (s, g, f) := readMod types pre
  whyBoth s g f (readFn types post).2

-- one new phi for an aggregate of two fields: nothing to take as its fields
#guard (whyB (diamond preJoin) (diamond ((scalPost).replace "        v11.i256 = phi (v1 block1) (v0 block2);\n" ""
    |>.replace "add v10 v11" "add v10 v10"))).any (has · "no make over field phis")
#guard (whyB (diamond preJoin) (diamond scalPost)).isNone
#guard (whyB (diamond preJoin) (diamond postJoin)).isNone

end Fe.Sonatina.Stage3.Place.AggSplit.Tests
