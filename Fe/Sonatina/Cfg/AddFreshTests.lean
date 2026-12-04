import Fe.Sonatina.Cfg.AddFresh
import Fe.Sonatina.Cfg.AdceHTests
import Fe.Sonatina.H.Tests

/-!
# Tests of `AddFresh` (`Cfg/AddFresh.lean`, `s3/aggcomb`)

`addOkB f g` on hand-written pairs in the IR text syntax, then the runs that say why the conditions are the ones they are.

Accepted (`g` is `f` with fresh definitions added): an `agg.make` and an `extract_value` of it at the head, in the middle and at
the end of a body; a fresh phi at the head and between two old ones; both in a block below the entry, with a loop.

Refused: an added `trunc_nuw` (`ub` for a word with a dropped bit set), `alloca` (it moves every later pointer), `evm_malloc`, a call
(the call relation answers them); an added statement or phi that binds a name `f` mentions; a removed statement; another terminator,
other parameters, another number of blocks.

Runs: an added `agg.make` or `extract_value` changes no outcome (also one that is stuck: `g` has no run, so nothing to match);
an added `trunc_nuw` of a word with a dropped bit makes `g` `ub` where `f` returns, and an added `alloca` changes the word a later
pointer has: the runs of `f` and `g` differ under an oracle, which is what `Pure` rules out.
-/

namespace Fe.Sonatina.Cfg.AddFresh.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests

def types : List String := ["type @p = {i256, i256};"]

/-- The text reads as a module with a function (`readMod` gives the default, empty function when it does not parse, which would make
    a refusal hold for nothing: every helper below asks for this first). -/
def reads (text : String) : Bool :=
  match H.Parse.parseModule (hdr types ++ text) with
  | .ok m => !m.funcs.isEmpty
  | .error _ => false

#guard !reads "func nonsense"

def ok (f g : String) : Bool := addOkB (readMod types f).2.2 (readFn types g).2

def accepts (f g : String) : Bool := (reads f && reads g && ok f g) || dbgTrace "refused" fun _ => false

def refuses (f g : String) : Bool := (reads f && reads g && !ok f g) || dbgTrace "accepted, or a text does not parse" fun _ => false

/-! ## Statements -/

def straight (extra1 extra2 extra3 : String) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
{extra1}        v1.i256 = add v0 1.i256;
{extra2}        v2.i256 = add v1 v1;
{extra3}        return v2;
}
"

def mk : String := "        v10.@p = agg.make @p v0 v0;\n        v11.i256 = extract_value v10 1.i256;\n"
def mk2 : String := (mk.replace "v10" "v20").replace "v11" "v21"
def mk3 : String := (mk.replace "v10" "v30").replace "v11" "v31"

#guard accepts (straight "" "" "") (straight mk "" "")
#guard accepts (straight "" "" "") (straight "" mk "")
#guard accepts (straight "" "" "") (straight "" "" mk)
#guard accepts (straight "" "" "") (straight mk mk2 mk3)
-- the same: nothing added
#guard accepts (straight "" "" "") (straight "" "" "")
-- the aggregate of values the original defines, read by a later fresh statement
#guard accepts (straight "" "" "")
  (straight "" "        v10.@p = agg.make @p v1 v1;\n        v11.i256 = extract_value v10 0.i256;\n        v12.@p = agg.make @p v11 v2;\n" "")

-- not `Pure`: ub, a change of the state, a call
#guard refuses (straight "" "" "") (straight "        v10.i8 = trunc_nuw v0 i8;\n" "" "")
#guard refuses (straight "" "" "") (straight "        v10.*i256 = alloca i256;\n" "" "")
#guard refuses (straight "" "" "") (straight "        v10.*i256 = evm_malloc v0;\n" "" "")
#guard refuses (straight "" "" "") (straight "        v10.i256 = call %main v0;\n" "" "")
-- a name `f` mentions: redefined, or read by `f`
#guard refuses (straight "" "" "") (straight "        v2.@p = agg.make @p v0 v0;\n" "" "")
#guard refuses (straight "" "" "") (straight "        v1.@p = agg.make @p v0 v0;\n" "" "")
-- a statement of `f` removed, or changed
#guard refuses (straight "" "" "") (straight "" "" "" |>.replace "v1.i256 = add v0 1.i256;\n" "")
#guard refuses (straight "" "" "") (straight "" "" "" |>.replace "add v1 v1" "add v1 v0")
-- another terminator
#guard refuses (straight "" "" "") (straight "" "" "" |>.replace "return v2" "return v1")
-- another parameter list
#guard refuses (straight "" "" "") ((straight "" "" "").replace "(v0.i256)" "(v0.i256, v9.i256)")

/-! ## Phis -/

def diamond (extra : String) (second : String := "") : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
        v1.i1 = eq v0 0.i256;
        br v1 block1 block2;
    block1:
        v2.i256 = add v0 1.i256;
        jump block3;
    block2:
        v3.i256 = add v0 2.i256;
        jump block3;
    block3:
{extra}        v4.i256 = phi (v2 block1) (v3 block2);
{second}        v5.i256 = add v4 v4;
        return v5;
}
"

def freshPhi : String := "        v20.i256 = phi (v2 block1) (v3 block2);\n"

-- a fresh phi, and a fresh make that reads it and the old phi
#guard accepts (diamond "") (diamond freshPhi "        v21.@p = agg.make @p v20 v4;\n")
-- a fresh phi in front of, and after, the old one
#guard accepts (diamond "") (diamond freshPhi)
#guard accepts (diamond "") ((diamond "").replace "v4.i256 = phi (v2 block1) (v3 block2);\n" "v4.i256 = phi (v2 block1) (v3 block2);\n        v20.i256 = phi (v3 block1) (v2 block2);\n")
#guard accepts (diamond "") (diamond "        v20.i256 = phi (v2 block1) (v3 block2);\n        v21.i256 = phi (v20 block1) (v4 block2);\n")
-- a fresh phi that reads the old phi's value on an edge that does not have it (the operand does not evaluate): `g` has no run, `f` stays
#guard accepts (diamond "") (diamond "        v20.i256 = phi (v4 block1) (v3 block2);\n")
-- a phi that binds a name `f` has
#guard refuses (diamond "") (diamond "        v5.i256 = phi (v2 block1) (v3 block2);\n")
-- a phi of `f` removed
#guard refuses (diamond "") ((diamond "").replace "        v4.i256 = phi (v2 block1) (v3 block2);\n" "")

/-! ## The runs -/

open Fe.Sonatina.H.Tests in
def runs (o : Oracle) (body : String) : String := outcome o (s!"type @p = \{i256, i256};\n" ++ prog body)

def retw (v : String) : String := s!"        evm_return_word {v};\n"

def base : String := "        v1.i256 = add 0.i256 7.i256;\n"

-- `agg.make` and `extract_value` change nothing, whether they bind or are stuck
def pureRun (extra : String) : List String :=
  [runs H.Tests.apart (base ++ extra ++ retw "v1"), runs H.Tests.same (base ++ extra ++ retw "v1")]

#guard pureRun "" == [runs H.Tests.apart (base ++ retw "v1"), runs H.Tests.same (base ++ retw "v1")]
#guard pureRun "" ==
  pureRun "        v10.@p = agg.make @p v1 v1;\n        v11.i256 = extract_value v10 1.i256;\n"
-- a stuck fresh statement (one field short): `g` has no run; it is no behaviour that `f` lacks
#guard (pureRun "        v10.@p = agg.make @p v1;\n").all (·.startsWith "stuck")
#guard (pureRun "").all (·.startsWith "return")

-- `trunc_nuw` of a word with a dropped bit is `ub`: `g` would halt where `f` returns (and an output's `ub` is not excused)
#guard (pureRun "        v10.i1 = trunc_nuw 2.i256 i1;\n") == ["ub", "ub"]
-- `alloca` moves the address of every later block: the word of a pointer differs (`apart` gives block `i` the word `2^200 (i + 1)`)
def ptrWord (extra : String) : String :=
  runs H.Tests.apart (extra ++ "        v8.*i256 = alloca i256;\n        v9.i256 = ptr_to_int v8 i256;\n" ++ retw "v9")

#guard ptrWord "" != ptrWord "        v7.*i256 = alloca i256;\n"
#guard ptrWord "" == ptrWord "        v10.@p = agg.make @p 1.i256 2.i256;\n"

end Fe.Sonatina.Cfg.AddFresh.Tests
