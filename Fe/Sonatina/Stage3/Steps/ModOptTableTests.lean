import Fe.Sonatina.Stage3.Steps.ModOpt
import Fe.Sonatina.H.Parse

/-!
# Tests of the table of module pass checkers (`s4/modsteps`, tip 3)

Each entry `ModOpt.table` takes from the section pipeline, under the name of the pass the record writes, on a hand-written
pair of modules (the step as the entry's own tests have it): accepted, and a mutant of the output refused by that pass's
checker (pass 0, under its name, not by the selection).  The record is one pass with one step of the pass's step kind listing,
in both sections, each function the output changed, as it stood before.  `cfg_cleanup`, `dead_func_elim` and `dead_arg_elim`
are in `ModOptTests.lean`.

| pass | step kind | checker | the pair |
|---|---|---|---|
| `aggregate_combine` | `aggregate_combine` | `AggAlias` | an `extract_value` of an `agg.make` is the field |
| `aggregate_scalarize` | `aggregate_scalarize` | `AggSplit` or `AdceNorm` | an aggregate phi split into field phis |
| `branch_canonicalize` | `branch_canonicalize` | `BrCanon`, else `BrCanonX` | `ne` to `eq`, the targets swapped; `is_zero (eq x 0)` to `is_zero x` |
| `load_store` | `load_store` | `LoadStore` | a load of the value just stored |
| `range_branch_simplify` | `range_branch_simplify` | `BranchPrune` (ranges) | a branch on `lt (and x 255) 256` |
| `sccp` | `sccp_fold` | `GepFold` or `SccpAlias` | `add 1 2` folded |
| `sccp` | `sccp_prune` | `BranchPrune`, else `BranchPruneX` | a `br_table` on an immediate made the jump to its case |
| `cfg_cleanup`, `sccp` | `cfg_cleanup` | `Merge` or `TrivPhi`, else `CleanupX` | a forwarding block whose phi nothing uses removed |
| `scalar_canonicalize` | `scalar_canonicalize` | `ScalarCanon` | `and (shr 56 x) 255` to `evm_byte 24 x` |
| `gvn` | `gvn_rewrite` | `Gvn` | a second identical `gep` removed |
| `licm` | `licm` | `LicmP` | a `gep` hoisted into a created preheader |
| `known_bits_simplify` | `known_bits_simplify` | `KbAlias` | `or x 0` is `x` |
| `object_load_store` | `object_load_store` | `AdceNorm` | a dead object and its projection removed |
-/

namespace Fe.Sonatina.Stage3.Place.ModOpt.TableTests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

def modOf (decls fn : String) : HModule :=
  match H.Parse.parseModule (hdr ++ decls ++ fn) with
  | .ok m => m
  | .error e => panic! e

/-- `ModOpt.check` and `ModOpt.why` from `pre` to `post` (both entries `main`, the declarations `decls`), the record one pass
    `name` whose one step `kind` lists every function of `pre` that `post` changed, as it stood in `pre`. -/
def run (name kind decls pre post : String) : Bool × Option (Nat × String × String × String) :=
  let U := modOf decls pre
  let M := modOf decls post
  let fs := U.funcs.filter fun f => M.func? f.name != some f
  let mo : Rec := [⟨name, .step ⟨[⟨kind, ⟨fs, fs⟩, {}⟩], ⟨[], []⟩, ⟨[], []⟩⟩⟩]
  (check ⟨U, "main", "main"⟩ ⟨M, "main", "main"⟩ mo [] [], why ⟨U, "main", "main"⟩ ⟨M, "main", "main"⟩ mo [] [])

def expect (what : String) (b : Bool) : IO Unit := unless b do throw (IO.userError what)

/-- The pair is a step: accepted; and the mutant is refused by the pass's checker. -/
def pair (name kind decls pre post mutant : String) : IO Unit := do
  expect s!"{name}: {pre} the step differs from nothing" (pre != post && post != mutant)
  match run name kind decls pre post with
  | (true, none) => pure ()
  | r => throw (IO.userError s!"{name}: expected accepted, got {repr r}")
  match run name kind decls pre mutant with
  | (false, some (0, n, _, _)) => expect s!"{name}: refused by {n}" (n == name)
  | r => throw (IO.userError s!"{name}: the mutant, expected refused by the pass, got {repr r}")

def sub (text a b : String) : String :=
  if (text.splitOn a).length > 1 then text.replace a b else panic! s!"no `{a}` in the text"

/-! ## Aggregates -/

def aggTypes : String := "type @p = {i256, i256};\n"

def combinePre : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.@p = agg.make @p v1 v0;
        v3.i256 = extract_value v2 0.i256;
        v4.i256 = add v3 v3;
        return v4;
}
"

def combinePost : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.@p = agg.make @p v1 v0;
        v4.i256 = add v1 v1;
        return v4;
}
"

#eval pair "aggregate_combine" "aggregate_combine" aggTypes combinePre combinePost (sub combinePost "add v1 v1" "add v0 v0")

def diamond (join : String) : String := s!"
func private %main(v0.i256, v1.i256) -> i256 \{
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
{join}}
"

def preJoin : String := "        v5.@p = phi (v3 block1) (v4 block2);
        v6.i256 = extract_value v5 0.i256;
        v7.i256 = extract_value v5 1.i256;
        v8.i256 = add v6 v7;
        return v8;
"

def postJoin (a : String) : String := s!"        v10.i256 = phi ({a}) (v1 block2);
        v11.i256 = phi (v1 block1) (v0 block2);
        v12.@p = agg.make @p v10 v11;
        v8.i256 = add v10 v11;
        return v8;
"

#eval pair "aggregate_scalarize" "aggregate_scalarize" aggTypes (diamond preJoin) (diamond (postJoin "v0 block1"))
  (diamond (postJoin "v1 block1"))

/-! ## Branches -/

def neEq : String := "
func private %main(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = ne v0 v1;
        br v2 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"

def neEqP : String := "
func private %main(v0.i256, v1.i256) -> i256 {
    block0:
        v3.i1 = eq v0 v1;
        br v3 block2 block1;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"

#eval pair "branch_canonicalize" "branch_canonicalize" "" neEq neEqP (sub neEqP "br v3 block2 block1" "br v3 block1 block2")

-- `BrCanonX`, the fallback (`brCanonXAs`): `eq x 0` read through `is_zero`, which `BrCanon` refuses
def isZeroEq (body term : String) : String := ("
func private %main(v0.i256) -> i256 {
    block0:
@B@
        @R@;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
".replace "@B@" body).replace "@R@" term

#eval pair "branch_canonicalize" "branch_canonicalize" ""
  (isZeroEq "        v1.i1 = eq v0 0.i256;\n        v2.i1 = is_zero v1;" "br v2 block1 block2")
  (isZeroEq "        v3.i1 = is_zero v0;" "br v3 block2 block1") (isZeroEq "        v3.i1 = is_zero v0;" "br v3 block1 block2")

/-! ## The block cleanup's fallback (`cleanupXAs`): a pair `Merge` refuses -/

def deadHop : String := "
func private %main(v0.i1, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block2;

    block2:
        v2.i256 = phi (v1 block0) (5.i256 block1);
        jump block3;

    block3:
        return v1;
}
"

def deadHopOut : String := "
func private %main(v0.i1, v1.i256) -> i256 {
    block0:
        br v0 block1 block3;

    block1:
        jump block3;

    block3:
        return v1;
}
"

#eval pair "cfg_cleanup" "cfg_cleanup" "" deadHop deadHopOut (sub deadHopOut "return v1;" "return 5.i256;")
#eval pair "sccp" "cfg_cleanup" "" deadHop deadHopOut (sub deadHopOut "return v1;" "return 5.i256;")

def rangeIn : String := "
func private %main() -> i256 {
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v5.i256 = and v0 255.i256;
        v1.i1 = lt v5 256.i256;
        br v1 block1 block2;

    block1:
        v2.i256 = add v5 1.i256;
        return v2;

    block2:
        return v5;
}
"

def rangeOut (t keep : String) : String := s!"
func private %main() -> i256 \{
    block0:
        v0.i256 = evm_calldata_load 4.i256;
        v5.i256 = and v0 255.i256;
        v1.i1 = lt v5 256.i256;
        jump {t};

    {keep}
}
"

#eval pair "range_branch_simplify" "range_branch_simplify" "" rangeIn
  (rangeOut "block1" "block1:\n        v2.i256 = add v5 1.i256;\n        return v2;")
  (rangeOut "block2" "block2:\n        return v5;")

/-! ## Memory, constants, canonical forms, known bits -/

def keepPre : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        v2.i256 = mload v1 i256;
        call %g v1;
        return v2;
}
"

def keepPost : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 v0 i256;
        call %g v1;
        return v0;
}
"

#eval pair "load_store" "load_store" "" keepPre keepPost (sub keepPost "return v0;" "return 1.i256;")

def sccpFn (body : String) : String := "
func private %main(v0.i256) -> i256 {
    block0:
        @B@
        return v9;
}
".replace "@B@" body

#eval pair "sccp" "sccp_fold" "" (sccpFn "v1.i256 = add 1.i256 2.i256;\n        v9.i256 = add v0 v1;")
  (sccpFn "v9.i256 = add v0 3.i256;") (sccpFn "v9.i256 = add v0 4.i256;")

def tableIn : String := "
func private %main(v0.i256) -> i256 {
    block0:
        br_table 2.i8 block3 (1.i256 block1) (2.i256 block2);

    block1:
        return 1.i256;

    block2:
        return v0;

    block3:
        return 3.i256;
}
"

def tableOut : String := "
func private %main(v0.i256) -> i256 {
    block0:
        jump block2;

    block2:
        return v0;
}
"

#eval pair "sccp" "sccp_prune" "" tableIn tableOut (sub tableOut "return v0;" "return 1.i256;")

def preByte : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = shr 56.i256 v0;
        v2.i256 = and v1 255.i256;
        v3.i256 = add v2 v2;
        return v3;
}
"

def postByte (i : Nat) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
        v2.i256 = evm_byte {i}.i256 v0;
        v3.i256 = add v2 v2;
        return v3;
}
"

#eval pair "scalar_canonicalize" "scalar_canonicalize" "" preByte (postByte 24) (postByte 25)

def kbPre : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i256 = or v1 0.i256;
        v3.i256 = add v2 v2;
        return v3;
}
"

def kbPost : String := "
func private %main(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v3.i256 = add v1 v1;
        return v3;
}
"

#eval pair "known_bits_simplify" "known_bits_simplify" "" kbPre kbPost (sub kbPost "add v1 v1" "add v0 v0")

/-! ## Value numbering and loop-invariant code motion -/

def gvnDecls : String := "type @p = {i64, i256};\nglobal private const [i64; 3] $a = [10, 20, 30];\n"

def gvnOne (body : String) : String := "
func private %main(v0.*[i256; 4], v1.i64, v2.i256, v11.i1, v12.*@p, v13.*[i256; 4]) -> i256 {
    block0:
        @B@
}
".replace "@B@" body

#eval pair "gvn" "gvn_rewrite" gvnDecls
  (gvnOne "v5.*i256 = gep v0 0.i64 2.i64;\n        v6.*i256 = gep v0 0.i64 2.i64;\n        v7.i256 = mload v6 i256;\n        return v7;")
  (gvnOne "v5.*i256 = gep v0 0.i64 2.i64;\n        v7.i256 = mload v5 i256;\n        return v7;")
  (gvnOne "v5.*i256 = gep v0 0.i64 2.i64;\n        v7.i256 = mload v0 i256;\n        return v7;")

/-- A loop whose header `block1` has one outside predecessor, `block0`, which also goes to the exit `block3`. -/
def licmFn (q0 pre hphi body : String) : String := (((("
func private %main(v0.*[i256; 4], v1.i64, v2.i256, v11.i1, v12.*@p) -> i256 {
    block0:
        @Q@
@P@
    block1:
        v3.i256 = phi @H@;
        v4.i1 = lt v3 v2;
        br v4 block2 block3;
    block2:
        @B@
        v9.i256 = add v3 v6;
        jump block1;
    block3:
        v8.i256 = phi (0.i256 block0) (v3 block1);
        return v8;
}
".replace "@Q@" q0).replace "@P@" pre).replace "@H@" hphi).replace "@B@" body)

def licmIn : String :=
  licmFn "br v11 block1 block3;" "" "(0.i256 block0) (v9 block2)" "v5.*i256 = gep v0 0.i64 2.i64;\n        v6.i256 = mload v5 i256;"

def licmOut (moved : String) : String :=
  licmFn "br v11 block4 block3;"
    ("    block4:\n        v20.i256 = phi (0.i256 block0);\n        " ++ moved ++ "\n        jump block1;")
    "(v20 block4) (v9 block2)" "v6.i256 = mload v5 i256;"

#eval pair "licm" "licm" gvnDecls licmIn (licmOut "v5.*i256 = gep v0 0.i64 2.i64;") (licmOut "v5.*i256 = gep v0 0.i64 3.i64;")

/-! ## Objects -/

def olsFn (body : String) : String := "
func private %main(v0.i256) -> i256 {
    block0:
        @B@
        return v3;
}
".replace "@B@" body

#eval pair "object_load_store" "object_load_store" "type @p = {i256, i256};\n"
  (olsFn "v1.objref<@p> = obj.alloc @p;\n        v2.objref<i256> = obj.proj v1 1.i256;\n        v3.i256 = add v0 1.i256;")
  (olsFn "v3.i256 = add v0 1.i256;")
  (olsFn "v3.i256 = add v0 2.i256;")

-- a field stored and loaded back: the load forwarded (`ObjLs`), the store and the root removed
#eval pair "object_load_store" "object_load_store" "type @p = {i256, i256};\n"
  (olsFn "v1.objref<@p> = obj.alloc @p;\n        v2.objref<i256> = obj.proj v1 1.i256;\n        obj.store v2 v0;\n        v3.i256 = obj.load v2;")
  ((olsFn "").replace "return v3;" "return v0;")
  ((olsFn "").replace "return v3;" "return 1.i256;")

end Fe.Sonatina.Stage3.Place.ModOpt.TableTests
