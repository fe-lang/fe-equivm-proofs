import Fe.Sonatina.H.Run
import Fe.Sonatina.H.Wf

/-!
# Tests of H

Small sections, each run by `runRuntime` under two oracles (blocks far apart, and blocks at
one address word), checking the outcome: the rules of §3.2–§3.4 and §3.7 one at a time, and
that `wfH` rejects what §3.7 lists; the module header's fixed memory limit, as both readers read
it.  Each `#guard` evaluates when the module builds.
-/

namespace Fe.Sonatina.H.Tests

open Ethereum Fe Fe.EVM Fe.Sonatina

/-- A runtime section of the module text, entered at `%main`. -/
def obj (text : String) : Object :=
  let m := (Parse.parseModule text).toOption.getD default
  let s : HSection := ⟨m, "main", [(".", 0, 0)]⟩
  ⟨s, s⟩

def apart : Oracle := { addr := fun i => 2 ^ 200 * (i.id + 1), fresh := fun _ _ => 0xab }
def same : Oracle := { addr := fun _ => 0x80, fresh := fun _ _ => 0 }

/-- The outcome in a few words, of a run in a call that may change state (`perm`) or not: the
    return data's first byte, or the kind of halt. -/
def outcomeIn (fork : Fork) (perm : Bool) (o : Oracle) (h : Object) : String :=
  let I : ExecutionEnv := { (default : ExecutionEnv) with header.fork := fork, perm }
  match runRuntime 100000 o h I
      (World.init ((∅ : AccountMap).insert I.codeOwner default) default) with
  | .halt (.ends (.error (.stop d _))) _ => s!"return {d.toList}"
  | .halt (.ends (.error (.revert d))) _ => s!"revert {d.toList}"
  | .halt (.ends (.error .trap)) _ => "trap"
  | .halt (.ends (.error .oob)) _ => "oob"
  | .halt (.ends (.error .static)) _ => "static"
  | .halt (.ends _) _ => "ends"
  | .halt .ub _ => "ub"
  | .halt .exhausted _ => "exhausted"
  | .stuck w => s!"stuck {w}"
  | .diverge _ => "diverge"
  | .fuel => "fuel"
  | .badOracle w => s!"badOracle {w}"
  | .ok _ => "returns"

/-- The same, on the fork Osaka. -/
def outcomeOf (perm : Bool) (o : Oracle) (h : Object) : String := outcomeIn .Osaka perm o h

/-- The outcome of a program on a fork. -/
def outcomeFork (fork : Fork) (o : Oracle) (text : String) : String := outcomeIn fork true o (obj text)

def outcome (o : Oracle) (text : String) : String := outcomeOf true o (obj text)

/-- Return the byte `v` (a word below 256) as one byte. -/
def ret1 (v : String) : String :=
  s!"        v90.*i256 = alloca i256;\n        mstore v90 {v} i256;\n        v91.i256 = ptr_to_int v90 i256;\n        v92.i256 = add v91 31.i256;\n        evm_return v92 1.i256;\n"

def prog (body : String) : String := s!"func private %main() \{\n    block0:\n{body}}\n"

-- A store and a load of a word in a block.
#guard outcome apart (prog ("        v1.*i256 = alloca i256;\n        mstore v1 7.i256 i256;\n        v2.i256 = mload v1 i256;\n" ++ ret1 "v2")) == "return [7]"

-- An access past the end of a block is `ub` (U1a), at any address word.
#guard outcome apart (prog "        v1.*i256 = alloca i256;\n        v2.*i256 = gep v1 1.i64;\n        mstore v2 7.i256 i256;\n        evm_stop;\n") == "ub"
#guard outcome same (prog "        v1.*i256 = alloca i256;\n        v2.*i256 = gep v1 1.i64;\n        mstore v2 7.i256 i256;\n        evm_stop;\n") == "ub"

-- An access through an integer address is `ub` (U1b), a zero-length one is not.
#guard outcome apart (prog "        mstore 0.i256 7.i256 i256;\n        evm_stop;\n") == "ub"
#guard outcome apart (prog "        evm_revert 0.i256 0.i256;\n") == "revert []"
#guard outcome apart (prog "        evm_revert 0.i256 36.i256;\n") == "ub"

-- A pointer stored to memory and loaded back keeps its origin (E3, §3.4) ...
#guard outcome apart (prog ("        v1.*i256 = alloca i256;\n        v2.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        v3.*i256 = mload v2 *i256;\n        mstore v3 9.i256 i256;\n        v4.i256 = mload v1 i256;\n" ++ ret1 "v4")) == "return [9]"
-- ... and through `evm_mcopy` (review 22 H2) ...
#guard outcome apart (prog ("        v1.*i256 = alloca i256;\n        v2.**i256 = alloca *i256;\n        v5.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        evm_mcopy v5 v2 32.i256;\n        v3.*i256 = mload v5 *i256;\n        mstore v3 9.i256 i256;\n        v4.i256 = mload v1 i256;\n" ++ ret1 "v4")) == "return [9]"
-- ... but not through storage, where it is a word (E3).
#guard outcome apart (prog "        v1.*i256 = alloca i256;\n        v2.i256 = ptr_to_int v1 i256;\n        evm_sstore 0.i256 v2;\n        v3.i256 = evm_sload 0.i256;\n        v4.*i256 = int_to_ptr v3 *i256;\n        mstore v4 9.i256 i256;\n        evm_stop;\n") == "ub"

-- Pointer arithmetic keeps the origin; a null test of a pointer into its block is false.
#guard outcome same (prog ("        v1.*i256 = alloca [i256; 2];\n        v2.i256 = ptr_to_int v1 i256;\n        v3.i256 = add v2 32.i256;\n        v4.*i256 = int_to_ptr v3 *i256;\n        mstore v4 5.i256 i256;\n        v5.i256 = sub v3 32.i256;\n        v6.i1 = is_zero v5;\n        v7.i256 = zext v6 i256;\n" ++ ret1 "v7")) == "return [0]"

-- Comparing pointers into different blocks depends on the address words (decision 2).
#guard outcome apart (prog ("        v1.*i256 = alloca i256;\n        v2.*i256 = alloca i256;\n        v3.i1 = eq v1 v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4")) == "return [0]"
#guard outcome same (prog ("        v1.*i256 = alloca i256;\n        v2.*i256 = alloca i256;\n        v3.i1 = eq v1 v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4")) == "return [1]"

-- Blocks never overlap in H, whatever their words.
#guard outcome same (prog ("        v1.*i256 = alloca i256;\n        v2.*i256 = alloca i256;\n        mstore v1 1.i256 i256;\n        mstore v2 2.i256 i256;\n        v3.i256 = mload v1 i256;\n" ++ ret1 "v3")) == "return [1]"

-- Fresh bytes are the oracle's (R2).
#guard outcome apart (prog ("        v1.*i256 = alloca i256;\n        v2.i256 = mload v1 i256;\n        v3.i256 = and v2 255.i256;\n" ++ ret1 "v3")) == "return [171]"

-- A narrow load of a word with upper bits set is `ub` (U2b).
#guard outcome apart (prog "        v1.*i256 = alloca i256;\n        mstore v1 2.i256 i256;\n        v2.i1 = mload v1 i1;\n        evm_stop;\n") == "ub"
#guard outcome apart (prog "        v1.*i256 = alloca i256;\n        mstore v1 1.i256 i256;\n        v2.i1 = mload v1 i1;\n        evm_stop;\n") == "return []"

-- `trunc_nuw` of a word with a dropped bit set is `ub` (U2c).
#guard outcome apart (prog "        v1.i1 = trunc_nuw 2.i256 i1;\n        evm_stop;\n") == "ub"

-- `evm_mload_bytes` reads at most 32 bytes (U5a), zero bytes without memory.
#guard outcome apart (prog "        v1.*i256 = alloca [i256; 2];\n        v2.i256 = evm_mload_bytes v1 33.i256;\n        evm_stop;\n") == "ub"
#guard outcome apart (prog ("        v2.i256 = evm_mload_bytes 0.i256 0.i256;\n" ++ ret1 "v2")) == "return [0]"
#guard outcome apart (prog ("        v1.*i256 = alloca i256;\n        mstore v1 258.i256 i256;\n        v4.i256 = ptr_to_int v1 i256;\n        v5.i256 = add v4 30.i256;\n        v2.i256 = evm_mload_bytes v5 1.i256;\n" ++ ret1 "v2")) == "return [1]"

-- A narrow typed load of the bytes of a pointer is `ub` (U2b): a pointer is no narrow integer, whatever
-- address its block has (under `same` the word is `0x80`, which fits the width).
#guard outcome same (prog "        v1.*i256 = alloca i256;\n        v2.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        v3.i64 = mload v2 i64;\n        evm_stop;\n") == "ub"
#guard outcome apart (prog "        v1.*i256 = alloca i256;\n        v2.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        v3.i64 = mload v2 i64;\n        evm_stop;\n") == "ub"
#guard outcome same (prog "        v1.*i256 = alloca i256;\n        v2.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        v3.i8 = mload v2 i8;\n        evm_stop;\n") == "ub"
#guard outcome same (prog "        v1.*i256 = alloca i256;\n        v2.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        v3.i1 = mload v2 i1;\n        evm_stop;\n") == "ub"
#guard outcome same (prog "        v1.*i256 = alloca i256;\n        v2.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        v3.i128 = mload v2 i128;\n        evm_stop;\n") == "ub"
-- ... a full-width load of them is the pointer, also at `i256`, with its origin ...
#guard outcome same (prog ("        v1.*i256 = alloca i256;\n        mstore v1 7.i256 i256;\n        v2.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        v3.i256 = mload v2 i256;\n        v4.i256 = mload v3 i256;\n" ++ ret1 "v4")) == "return [7]"
#guard outcome apart (prog ("        v1.*i256 = alloca i256;\n        mstore v1 7.i256 i256;\n        v2.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        v3.i256 = mload v2 i256;\n        v4.i256 = mload v3 i256;\n" ++ ret1 "v4")) == "return [7]"
-- ... a copy of the bytes (`evm_mcopy`) is defined and is still a pointer, so a narrow load of the copy is `ub` ...
#guard outcome same (prog ("        v1.*i256 = alloca i256;\n        mstore v1 7.i256 i256;\n        v2.**i256 = alloca *i256;\n        v5.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        evm_mcopy v5 v2 32.i256;\n        v3.i256 = mload v5 i256;\n        v4.i256 = mload v3 i256;\n" ++ ret1 "v4")) == "return [7]"
#guard outcome same (prog "        v1.*i256 = alloca i256;\n        v2.**i256 = alloca *i256;\n        v5.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        evm_mcopy v5 v2 32.i256;\n        v3.i64 = mload v5 i64;\n        evm_stop;\n") == "ub"
-- ... and so is a read of them as bytes (`evm_mload_bytes`): the bytes of the address word.
#guard outcome same (prog ("        v1.*i256 = alloca i256;\n        v2.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        v3.i256 = evm_mload_bytes v2 32.i256;\n" ++ ret1 "v3")) == "return [128]"
#guard outcome same (prog ("        v1.*i256 = alloca i256;\n        v2.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        v4.i256 = ptr_to_int v2 i256;\n        v5.i256 = add v4 31.i256;\n        v3.i256 = evm_mload_bytes v5 1.i256;\n" ++ ret1 "v3")) == "return [128]"
#guard outcome same (prog ("        v1.*i256 = alloca i256;\n        v2.**i256 = alloca *i256;\n        mstore v2 v1 *i256;\n        v3.i256 = evm_mload_bytes v2 8.i256;\n" ++ ret1 "v3")) == "return [0]"
-- `trunc_nuw` of a pointer to a narrow type is `ub` (U2c), whatever its word is, also after a cast ...
#guard outcome same (prog "        v1.*i256 = alloca i256;\n        v3.i64 = trunc_nuw v1 i64;\n        evm_stop;\n") == "ub"
#guard outcome apart (prog "        v1.*i256 = alloca i256;\n        v3.i64 = trunc_nuw v1 i64;\n        evm_stop;\n") == "ub"
#guard outcome same (prog "        v1.*i256 = alloca i256;\n        v2.i256 = ptr_to_int v1 i256;\n        v3.i8 = trunc_nuw v2 i8;\n        evm_stop;\n") == "ub"
#guard outcome same (prog "        v1.*i256 = alloca i256;\n        v2.i256 = ptr_to_int v1 i256;\n        v3.i256 = add v2 1.i256;\n        v4.i1 = trunc_nuw v3 i1;\n        evm_stop;\n") == "ub"
-- ... but an integer, or a word with its origin dropped (masked, `bitcast` to a narrow type), is as before.
#guard outcome same (prog ("        v1.i64 = trunc_nuw 5.i256 i64;\n        v2.i256 = zext v1 i256;\n" ++ ret1 "v2")) == "return [5]"
#guard outcome same (prog ("        v1.*i256 = alloca i256;\n        v2.i256 = ptr_to_int v1 i256;\n        v3.i256 = and v2 255.i256;\n        v4.i64 = trunc_nuw v3 i64;\n        v5.i256 = zext v4 i256;\n" ++ ret1 "v5")) == "return [128]"
-- `ctz` is the count on Osaka and the EVM's invalid instruction before it, as `clz` is (EVM legalization
-- expands it through `CLZ`); `wfH` has no lowering for it.
#guard outcome apart (prog ("        v1.i256 = ctz 8.i256;\n" ++ ret1 "v1")) == "return [3]"
#guard outcome apart (prog ("        v1.i256 = ctz 0.i256;\n" ++ ret1 "v1")) == "return [0]"
#guard outcome apart (prog ("        v1.i64 = ctz 8.i64;\n        v2.i256 = zext v1 i256;\n" ++ ret1 "v2")) == "return [3]"
#guard outcomeFork .Cancun apart (prog ("        v1.i256 = ctz 8.i256;\n" ++ ret1 "v1")) == "trap"
#guard outcomeFork .Cancun apart (prog ("        v1.i64 = ctz 8.i64;\n        v2.i256 = zext v1 i256;\n" ++ ret1 "v2")) == "trap"
#guard outcomeFork .Cancun apart (prog ("        v1.i256 = clz 8.i256;\n" ++ ret1 "v1")) == "trap"
#guard outcomeFork .Osaka apart (prog ("        v1.i256 = clz 8.i256;\n" ++ ret1 "v1")) == "return [252]"
-- A program that does not run the `ctz` does not trap.
#guard outcomeFork .Cancun apart (prog "        br 0.i1 block1 block2;\n    block1:\n        v1.i256 = ctz 8.i256;\n        evm_stop;\n    block2:\n        evm_stop;\n") == "return []"

-- The heap budget: a request of `2 ^ 255` bytes exhausts it (§3.3).
#guard outcome apart (prog "        v1.*i256 = evm_malloc -57896044618658097711785492504343953926634992332820282019728792003956564819968.i256;\n        evm_stop;\n") == "exhausted"

-- `evm_return_code` returns code, touching no memory (E5); `unreachable` traps.
#guard outcome apart (prog "        evm_return_code 0.i256 2.i256;\n") == "return [0, 0]"
#guard outcome apart (prog "        unreachable;\n") == "trap"

-- A section entry that returns has no outcome.
#guard outcome apart (prog "        return;\n") == "returns"

-- `wfH` rejects what H does not define (§3.7).
def reasons (text : String) : List String := (wfReasons (obj text).runtime).map (·.1)

#guard reasons (prog "        evm_stop;\n") == []
#guard reasons (prog "        v1.i256 = evm_msize;\n        evm_stop;\n") == ["msize"]
#guard reasons (prog "        v1.i256 = udiv 1.i256 0.i256;\n        evm_stop;\n") == ["genericDiv"]
#guard reasons (prog "        v1.i256 = select 1.i1 1.i256 0.i256;\n        evm_stop;\n") == ["select"]
-- `ctz` has no lowering (H traps on it before Osaka, the machine IR's does not); `clz` has one.
#guard reasons (prog "        v1.i256 = ctz 8.i256;\n        evm_stop;\n") == ["ctz"]
#guard reasons (prog "        v1.i256 = clz 8.i256;\n        evm_stop;\n") == []
#guard reasons (prog "        return;\n") == ["entryReturns"]
#guard reasons (prog "        call %nowhere;\n        evm_stop;\n") == ["callSig"]
#guard reasons (prog "        br_table 0.i256 (0.i256 block0);\n") == ["cfg", "brTable"]

/-! ## Review 24 -/

-- `bitcast *T i256` keeps the origin, as `ptr_to_int` does (H1).
#guard outcome apart (prog ("        v1.*i256 = alloca i256;\n        v2.i256 = bitcast v1 i256;\n        v3.*i256 = int_to_ptr v2 *i256;\n        mstore v3 9.i256 i256;\n        v4.i256 = mload v1 i256;\n" ++ ret1 "v4")) == "return [9]"
#guard outcome same (prog ("        v1.*i256 = alloca i256;\n        v2.i256 = bitcast v1 i256;\n        v3.*i256 = int_to_ptr v2 *i256;\n        mstore v3 9.i256 i256;\n        v4.i256 = mload v1 i256;\n" ++ ret1 "v4")) == "return [9]"
-- `bitcast` to a narrow integer is on the word: no origin.
#guard outcome apart (prog "        v1.*i256 = alloca i256;\n        v2.i64 = bitcast v1 i64;\n        v3.i256 = zext v2 i256;\n        v4.*i256 = int_to_ptr v3 *i256;\n        mstore v4 9.i256 i256;\n        evm_stop;\n") == "ub"

-- Failures other than memory come first (M2): a read past the return data exits `oob`, a log,
-- a creation or a call moving value under a static call exits `static`, too much init code
-- diverges, all at an integer address that would be `ub`.
#guard outcome apart (prog "        evm_return_data_copy 0.i256 0.i256 1.i256;\n        evm_stop;\n") == "oob"
#guard outcome apart (prog "        v1.*i256 = alloca i256;\n        evm_return_data_copy v1 0.i256 0.i256;\n        evm_stop;\n") == "return []"
#guard outcomeOf false apart (obj (prog "        evm_log0 0.i256 32.i256;\n        evm_stop;\n")) == "static"
#guard outcomeOf true apart (obj (prog "        evm_log0 0.i256 32.i256;\n        evm_stop;\n")) == "ub"
#guard outcomeOf false apart (obj (prog "        v1.i256 = evm_create 0.i256 0.i256 32.i256;\n        evm_stop;\n")) == "static"
#guard outcome apart (prog "        v1.i256 = evm_create 0.i256 0.i256 49153.i256;\n        evm_stop;\n") == "diverge"
#guard outcome apart (prog "        v1.i256 = evm_create 0.i256 0.i256 49152.i256;\n        evm_stop;\n") == "ub"
#guard outcomeOf false apart (obj (prog "        v1.i256 = evm_call 0.i256 0.i256 1.i256 0.i256 32.i256 0.i256 0.i256;\n        evm_stop;\n")) == "static"
#guard outcomeOf false apart (obj (prog "        v1.i256 = evm_call 0.i256 0.i256 0.i256 0.i256 32.i256 0.i256 0.i256;\n        evm_stop;\n")) == "ub"

/-! Sections built directly, for what the reader does not produce. -/

def i256 : Ty := .int 256
def k (n : Nat) : Operand := .imm 256 n
def v (n : Nat) : Operand := .var n
def stop : HTerm := .base .evmStop
def func (name : String) (blocks : List HBlock) (params : List (Nat × Ty) := [])
    (rets : List Ty := []) : HFunc := ⟨name, params, rets, blocks⟩
def blk (id : Nat) (body : List HStmt) (term : HTerm) (phis : List Phi := []) : HBlock :=
  ⟨id, phis, body, term⟩
/-- A section of these functions and structs, entered at `main`. -/
def sec (funcs : List HFunc) (structs : List (String × List Ty) := [])
    (symbols : List (String × Nat × Nat) := [(".", 0, 0)]) : HSection :=
  ⟨⟨structs, funcs, some 0, []⟩, "main", symbols⟩
/-- A section whose `main` is one block. -/
def main1 (body : List HStmt) (term : HTerm := stop) : HSection := sec [func "main" [blk 0 body term]]
def rs (s : HSection) : List String := ((wfReasons s).map (·.1)).eraseDups
def run1 (body : List HStmt) (term : HTerm := stop) : String := outcomeOf true apart ⟨main1 body term, main1 body term⟩
def add1 : HStmt := ⟨[(1, i256)], .base (.bin .add (k 1) (k 2))⟩

#guard rs (main1 [add1]) == []
-- The entry has no parameters (it runs on none).
#guard rs (sec [func "main" [blk 0 [] stop] [(0, i256)]]) == ["entryParams"]
#guard (outcomeOf true apart (let s := sec [func "main" [blk 0 [] stop] [(0, i256)]]; ⟨s, s⟩)).startsWith "stuck"
#guard rs (sec [func "other" [blk 0 [] stop]]) == ["noEntry"]
-- Function and struct names are unique.
#guard rs (sec [func "main" [blk 0 [] stop], func "main" [blk 0 [] stop]]) == ["duplicateFunc"]
#guard rs (sec [func "main" [blk 0 [] stop], func "f" [blk 0 [] stop]]) == []
#guard rs (sec [func "main" [blk 0 [] stop]] [("s", [i256]), ("s", [.int 1])]) == ["duplicateStruct"]
#guard rs (sec [func "main" [blk 0 [] stop]] [("s", [i256]), ("t", [.int 1])]) == []
-- Symbols are in range, and exist.
#guard rs (sec [func "main" [blk 0 [] stop]] [] [(".", 2 ^ 256, 0)]) == ["symbolRange"]
#guard rs (sec [func "main" [blk 0 [] stop]] [] [(".", 0, 2 ^ 256)]) == ["symbolRange"]
#guard rs (sec [func "main" [blk 0 [] stop]] [] [(".", 2 ^ 256 - 1, 2 ^ 256 - 1)]) == []
#guard rs (main1 [⟨[(1, i256)], .base (.symAddr "nosuch")⟩]) == ["symbol"]
#guard rs (main1 [⟨[(1, i256)], .base (.symSize ".")⟩]) == []
-- Every value is defined once, and its definition dominates its uses.
#guard rs (main1 [add1, add1]) == ["duplicateDef"]
#guard rs (main1 [⟨[(2, i256)], .base (.bin .add (v 1) (k 1))⟩, add1]) == ["dominance"]
#guard rs (main1 [add1, ⟨[(2, i256)], .base (.bin .add (v 1) (k 1))⟩]) == []
#guard rs (sec [func "main" [blk 0 [] (.base (.br (.imm 1 1) 1 2)),
    blk 1 [add1] (.base (.jump 3)), blk 2 [] (.base (.jump 3)),
    blk 3 [⟨[(2, i256)], .base (.bin .add (v 1) (k 1))⟩] stop]]) == ["dominance"]
#guard rs (sec [func "main" [blk 0 [] (.base (.br (.imm 1 1) 1 2)),
    blk 1 [add1, ⟨[(2, i256)], .base (.bin .add (v 1) (k 1))⟩] (.base (.jump 3)),
    blk 2 [] (.base (.jump 3)), blk 3 [] stop]]) == []
-- A phi's operand is defined at the end of its predecessor.
#guard rs (sec [func "main" [blk 0 [] (.base (.jump 1)),
    blk 1 [add1] stop [⟨2, i256, [(v 1, 0)]⟩]]]) == ["dominance"]
#guard rs (sec [func "main" [blk 0 [add1] (.base (.jump 1)),
    blk 1 [] stop [⟨2, i256, [(v 1, 0)]⟩]]]) == []
-- Operands are declared, also in a block that never runs; immediates are of a width, in range.
#guard rs (main1 [⟨[(2, i256)], .base (.bin .add (v 9) (k 1))⟩]) == ["dominance", "undeclared"]
#guard rs (sec [func "main" [blk 0 [] stop, blk 1 [⟨[(2, i256)], .base (.bin .add (v 9) (k 1))⟩] stop]]) == ["undeclared"]
#guard rs (main1 [⟨[(1, .int 1)], .base (.cmp .eq (.imm 7 1) (.imm 7 1))⟩]) == ["imm"]
#guard rs (main1 [⟨[(1, .int 1)], .base (.cmp .eq (.imm 8 256) (.imm 8 1))⟩]) == ["imm"]
#guard rs (main1 [⟨[(1, .int 1)], .base (.cmp .eq (.imm 8 255) (.imm 8 1))⟩]) == []
#guard rs (main1 [] (.base (.evmRevert (.imm 256 (2 ^ 256)) (k 0)))) == ["imm"]
-- Operands taken at one width have it.
#guard rs (main1 [⟨[(1, i256)], .base (.bin .add (k 1) (.imm 8 1))⟩]) == ["operandType"]
#guard rs (main1 [⟨[(1, .int 1)], .base (.cmp .lt (k 1) (.imm 8 1))⟩]) == ["operandType"]
#guard rs (main1 [⟨[(1, i256), (2, .int 1)], .base (.ovf .uaddo (k 1) (.imm 8 1))⟩]) == ["operandType"]
#guard rs (main1 [⟨[(1, .int 8), (2, .int 1)], .base (.ovf .uaddo (.imm 8 1) (.imm 8 1))⟩]) == []
#guard rs (main1 [⟨[(1, .ptr i256)], .base (.alloca i256)⟩, ⟨[], .base (.mstore (v 1) (.imm 8 1) i256)⟩]) == ["operandType"]
#guard rs (main1 [⟨[(1, .ptr i256)], .base (.alloca i256)⟩, ⟨[], .base (.mstore (v 1) (.imm 8 1) (.int 8))⟩]) == []
-- A store of a value not of its type is stuck in H.
#guard (run1 [⟨[(1, .ptr i256)], .base (.alloca i256)⟩, ⟨[], .base (.mstore (v 1) (.imm 8 1) i256)⟩]).startsWith "stuck"
-- A statement binds the values its instruction gives, at their widths.
#guard rs (main1 [⟨[], .base (.bin .add (k 1) (k 2))⟩]) == ["results"]
#guard rs (main1 [⟨[(1, .int 8)], .base (.bin .add (k 1) (k 2))⟩]) == ["resultType"]
#guard rs (main1 [⟨[(1, i256)], .base (.cmp .eq (k 1) (k 2))⟩]) == ["resultType"]
#guard rs (main1 [⟨[(1, .ptr i256)], .base (.bin .add (k 1) (k 2))⟩]) == []
#guard (run1 [⟨[(1, i256)], .base (.cmp .eq (k 1) (k 2))⟩]).startsWith "stuck"
-- A phi's operands have its width.
#guard rs (sec [func "main" [blk 0 [] (.base (.jump 1)), blk 1 [] stop [⟨2, .int 8, [(k 1, 0)]⟩]]]) == ["phiType"]
#guard rs (sec [func "main" [blk 0 [] (.base (.jump 1)), blk 1 [] stop [⟨2, .int 8, [(.imm 8 1, 0)]⟩]]]) == []
-- Calls, returns: arity and widths.
def callee : HFunc := func "f" [blk 0 [] (.base (.ret [v 0]))] [(0, i256)] [i256]
def caller (args : List Operand) (dsts : List (Nat × Ty)) : HSection :=
  sec [func "main" [blk 0 [⟨dsts, .base (.call "f" args)⟩] stop], callee]
#guard rs (caller [k 1] [(1, i256)]) == []
#guard rs (caller [.imm 8 1] [(1, i256)]) == ["callSig"]
#guard rs (caller [] [(1, i256)]) == ["callSig"]
#guard rs (caller [k 1] [(1, .int 8)]) == ["resultType"]
#guard rs (caller [k 1] []) == ["results"]
#guard rs (sec [func "main" [blk 0 [⟨[(1, i256)], .base (.call "f" [k 1])⟩] stop],
    func "f" [blk 0 [] (.base (.ret [.imm 8 1]))] [(0, i256)] [i256]]) == ["retType"]
#guard rs (sec [func "main" [blk 0 [⟨[(1, i256)], .base (.call "f" [k 1])⟩] stop],
    func "f" [blk 0 [] (.base (.ret []))] [(0, i256)] [i256]]) == ["ret"]
-- EVM operations have their exact number of operands, `evm_log` its topics (M1).
#guard rs (main1 [⟨[(1, i256)], .base (.evm .sload [])⟩]) == ["evmArity"]
#guard rs (main1 [⟨[], .base (.evm (.log 1) [k 0, k 0])⟩]) == ["evmArity"]
#guard rs (main1 [⟨[], .base (.evm (.log 5) [k 0, k 0, k 1, k 2, k 3, k 4, k 5])⟩]) == ["evmArity"]
#guard rs (main1 [⟨[], .base (.evm (.log 1) [k 0, k 0, k 7])⟩]) == []
#guard (run1 [⟨[], .base (.evm (.log 1) [k 0, k 0])⟩]).startsWith "stuck"
#guard run1 [⟨[], .base (.evm (.log 1) [k 0, k 0, k 7])⟩] == "return []"
#guard rs (main1 [⟨[], .base (.evm .sload [k 0])⟩]) == ["results"]
-- `evm_exp`, `evm_byte`, `evm_sign_extend` at `i256` only.
#guard rs (main1 [⟨[(1, .int 8)], .base (.bin .evmExp (.imm 8 2) (.imm 8 9))⟩]) == ["evmWidth"]
#guard (run1 [⟨[(1, .int 8)], .base (.bin .evmExp (.imm 8 2) (.imm 8 9))⟩]).startsWith "stuck"
#guard rs (main1 [⟨[(1, i256)], .base (.bin .evmExp (k 2) (k 9))⟩]) == []
-- Types of memory accesses and casts are value types; of `sat` and `trunc_nuw` integers (M1, L2).
#guard rs (main1 [⟨[(1, .ptr i256)], .base (.alloca i256)⟩, ⟨[], .base (.mstore (v 1) (.imm 256 1) (.int 7))⟩]) == ["memType"]
#guard rs (main1 [⟨[(1, i256)], .base (.cast .zext (.imm 1 1) .unit)⟩]) == ["castType"]
#guard rs (main1 [⟨[(1, i256)], .base (.cast .zext (.imm 1 1) i256)⟩]) == []
#guard rs (main1 [⟨[(1, i256)], .base (.sat .uadd (k 1) (k 2) .unit)⟩]) == ["satType"]
#guard rs (main1 [⟨[(1, i256)], .base (.sat .uadd (k 1) (k 2) (.ptr i256))⟩]) == ["satType"]
#guard (run1 [⟨[(1, i256)], .base (.sat .uadd (k 1) (k 2) .unit)⟩]).startsWith "stuck"
#guard rs (main1 [⟨[(1, i256)], .base (.sat .uadd (k 1) (k 2) (.int 8))⟩]) == []
#guard rs (main1 [⟨[(1, .ptr i256)], .truncNuw (k 1) (.ptr i256)⟩]) == ["truncNuw"]
#guard (run1 [⟨[(1, .ptr i256)], .truncNuw (k 1) (.ptr i256)⟩]).startsWith "stuck"
#guard rs (main1 [⟨[(1, .int 8)], .truncNuw (k 1) (.int 8)⟩]) == []
-- An `alloca` has a size some address word fits.
#guard rs (main1 [⟨[(1, .ptr i256)], .base (.alloca (.struct "nope"))⟩]) == ["allocaType"]
#guard rs (main1 [⟨[(1, .ptr i256)], .base (.alloca (.array i256 (2 ^ 251)))⟩]) == ["allocaSize"]
#guard rs (main1 [⟨[(1, .ptr i256)], .base (.alloca (.array i256 (2 ^ 250)))⟩]) == []
-- A `gep`'s base is declared at the type it carries.
#guard rs (main1 [⟨[(1, i256)], .base (.bin .add (k 1) (k 2))⟩,
    ⟨[(2, .ptr i256)], .gep (.ptr i256) (v 1) [k 0]⟩]) == ["gep"]
#guard rs (main1 [⟨[(1, .ptr i256)], .base (.alloca i256)⟩, ⟨[(2, .ptr i256)], .gep (.ptr i256) (v 1) [k 0]⟩]) == []
-- Values are of value types; no aggregates, no function pointers.
#guard rs (main1 [⟨[(1, .struct "s")], .base (.bin .add (k 1) (k 2))⟩]) == ["aggregateValue", "resultType"]
#guard rs (main1 [⟨[(1, i256)], .base (.funcPtr "main")⟩]) == ["funcPtr"]
#guard rs (main1 [⟨[(1, i256)], .base (.extractValue (k 0) (k 0))⟩]) == ["aggregate"]
#guard rs (sec [func "main" []]) == ["cfg"]
-- `select` evaluates both arms (L1), and stays rejected until #625; its arms have one width.
#guard (run1 [⟨[(1, i256)], .base (.select (.imm 1 1) (k 5) (v 9))⟩]).startsWith "stuck"
#guard rs (main1 [⟨[(1, i256)], .base (.select (.imm 1 1) (k 5) (k 6))⟩]) == ["select"]
#guard rs (main1 [⟨[(1, i256)], .base (.select (.imm 1 1) (k 5) (.imm 8 6))⟩]) == ["select", "operandType"]

/-! ## `evm_revert_word` (decision 9.2) -/

/-- The outcome of a revert with the selector's four bytes and the word's 32. -/
def revertOf (sel : List Nat) (word : List Nat) : String :=
  s!"revert {sel ++ List.replicate (32 - word.length) 0 ++ word}"

-- An immediate selector: `Panic(0x11)`, the 36 bytes, touching no memory (an `evm_revert` of
-- the same bytes at address 0 is `ub`, line 63).
#guard outcome apart (prog "        evm_revert_word 1313373041.i32 17.i256;\n") ==
  revertOf [0x4e, 0x48, 0x7b, 0x71] [17]
#guard outcome same (prog "        evm_revert_word 1313373041.i32 17.i256;\n") ==
  revertOf [0x4e, 0x48, 0x7b, 0x71] [17]
-- An `i256` selector, as EVM legalization widens it: its low four bytes, also of `2 ^ 32` or more.
#guard outcome apart (prog "        evm_revert_word 1313373041.i256 17.i256;\n") ==
  revertOf [0x4e, 0x48, 0x7b, 0x71] [17]
#guard outcome apart (prog "        evm_revert_word 5608340337.i256 17.i256;\n") ==
  revertOf [0x4e, 0x48, 0x7b, 0x71] [17]
#guard outcome apart (prog "        evm_revert_word -1.i256 0.i256;\n") == revertOf [255, 255, 255, 255] []
-- A selector of `2 ^ 31` or more, written negative.
#guard outcome apart (prog "        evm_revert_word -1.i32 0.i256;\n") == revertOf [255, 255, 255, 255] []
-- Computed operands: the selector a value of type `i32`, the word a value.
#guard outcome apart (prog "        v1.i32 = add 1313373040.i32 1.i32;\n        v2.i256 = add 65.i256 0.i256;\n        evm_revert_word v1 v2;\n") ==
  revertOf [0x4e, 0x48, 0x7b, 0x71] [65]
-- A selector truncated from a wider word keeps its low four bytes.
#guard outcome apart (prog "        v1.i256 = add 4294967296.i256 8.i256;\n        v2.i32 = trunc v1 i32;\n        evm_revert_word v2 1.i256;\n") ==
  revertOf [0, 0, 0, 8] [1]
-- A pointer as the word is its address word (2 ^ 200 under `apart`), as an `evm_sstore` value is.
#guard outcome apart (prog "        v1.*i256 = alloca i256;\n        evm_revert_word 0.i32 v1;\n") ==
  revertOf [0, 0, 0, 0] (1 :: List.replicate 25 0)
#guard outcome same (prog "        v1.*i256 = alloca i256;\n        evm_revert_word 0.i32 v1;\n") ==
  revertOf [0, 0, 0, 0] [0x80]
-- Its operands are values; `wfH` types them: the selector an `i32`, the word of width 256.
#guard (outcome apart (prog "        evm_revert_word v7 0.i256;\n")).startsWith "stuck"
#guard rs (main1 [] (.revertWord (.imm 32 1) (k 0))) == []
#guard rs (main1 [⟨[(1, .ptr i256)], .base (.alloca i256)⟩] (.revertWord (.imm 32 1) (v 1))) == []
#guard rs (main1 [] (.revertWord (k 1) (k 0))) == []
#guard rs (main1 [] (.revertWord (.imm 64 1) (k 0))) == ["operandType"]
#guard rs (main1 [] (.revertWord (.imm 32 1) (.imm 32 0))) == ["operandType"]
#guard rs (main1 [] (.revertWord (.imm 32 (2 ^ 32)) (k 0))) == ["imm"]
#guard rs (main1 [] (.revertWord (v 9) (k 0))) == ["dominance", "undeclared"]

/-! ## `evm_return_word` and `evm_revert_bare_word` (sidecar version 13) -/

/-- The outcome of a return or revert with the 32 bytes of the word whose significant bytes are `word`. -/
def wordOf (kind : String) (word : List Nat) : String :=
  s!"{kind} {List.replicate (32 - word.length) 0 ++ word}"

-- An immediate, touching no memory (an `evm_return` of the same bytes at address 0 is `ub`).
#guard outcome apart (prog "        evm_return_word 258.i256;\n") == wordOf "return" [1, 2]
#guard outcome apart (prog "        evm_revert_bare_word 258.i256;\n") == wordOf "revert" [1, 2]
#guard outcome apart (prog "        evm_return_word 0.i256;\n") == wordOf "return" []
#guard outcome apart (prog "        evm_revert_bare_word 0.i256;\n") == wordOf "revert" []
#guard outcome apart (prog "        evm_return_word -1.i256;\n") == wordOf "return" (List.replicate 32 255)
#guard outcome apart (prog "        evm_revert_bare_word -1.i256;\n") == wordOf "revert" (List.replicate 32 255)
-- A computed word.
#guard outcome apart (prog "        v1.i256 = add 65.i256 1.i256;\n        evm_return_word v1;\n") == wordOf "return" [66]
#guard outcome apart (prog "        v1.i256 = add 65.i256 1.i256;\n        evm_revert_bare_word v1;\n") == wordOf "revert" [66]
-- A pointer is its address word (2 ^ 200 under `apart`), as the operands of `evm_revert_word` are.
#guard outcome apart (prog "        v1.*i256 = alloca i256;\n        v2.i256 = ptr_to_int v1 i256;\n        evm_return_word v2;\n") ==
  wordOf "return" (1 :: List.replicate 25 0)
#guard outcome same (prog "        v1.*i256 = alloca i256;\n        v2.i256 = ptr_to_int v1 i256;\n        evm_return_word v2;\n") ==
  wordOf "return" [0x80]
#guard outcome apart (prog "        v1.*i256 = alloca i256;\n        evm_revert_bare_word v1;\n") ==
  wordOf "revert" (1 :: List.replicate 25 0)

/-- The pair a word terminal replaces: a fresh 32-byte buffer, the word stored in it, the buffer returned (`ret` is
    `evm_return` or `evm_revert`), after the statements `pre`. -/
def pairProg (pre w ret : String) : String :=
  prog s!"{pre}        v1.*i256 = evm_malloc 32.i256;\n        v2.i256 = ptr_to_int v1 i256;\n        mstore v2 {w} i256;\n        {ret} v2 32.i256;\n"

/-- The terminal. -/
def wordProg (pre w ret : String) : String := prog s!"{pre}        {ret} {w};\n"

-- The terminal and the pair it replaces end alike, for a value, a computed value and a pointer, whatever the addresses.
def ptrPre : String := "        v5.*i256 = alloca i256;\n        v6.i256 = ptr_to_int v5 i256;\n"
def addPre : String := "        v5.i256 = add 65.i256 1.i256;\n"
#guard [apart, same].all fun o =>
  outcome o (pairProg "" "7.i256" "evm_return") == outcome o (wordProg "" "7.i256" "evm_return_word") &&
  outcome o (pairProg "" "7.i256" "evm_revert") == outcome o (wordProg "" "7.i256" "evm_revert_bare_word") &&
  outcome o (pairProg addPre "v5" "evm_return") == outcome o (wordProg addPre "v5" "evm_return_word") &&
  outcome o (pairProg ptrPre "v6" "evm_return") == outcome o (wordProg ptrPre "v6" "evm_return_word") &&
  outcome o (pairProg ptrPre "v6" "evm_revert") == outcome o (wordProg ptrPre "v6" "evm_revert_bare_word")
#guard outcome apart (pairProg ptrPre "v6" "evm_return") == wordOf "return" (1 :: List.replicate 25 0)
-- An unbound operand and an aggregate one are stuck.
#guard (outcome apart (prog "        evm_return_word v7;\n")).startsWith "stuck"
#guard (outcome apart (prog "        evm_revert_bare_word v7;\n")).startsWith "stuck"
#guard (run1 [⟨[(1, .array i256 2)], .aggMake (.array i256 2) [.op (k 1), .op (k 2)]⟩] (.returnWord (v 1))).startsWith "stuck"
#guard (run1 [⟨[(1, .array i256 2)], .aggMake (.array i256 2) [.op (k 1), .op (k 2)]⟩] (.revertBareWord (v 1))).startsWith "stuck"
-- The terminals have no successor and the skeleton of a halt that reads the word (one operand).
#guard (HTerm.returnWord (k 0)).succs == [] && (HTerm.revertBareWord (v 1)).succs == []
#guard (HTerm.returnWord (k 0)).skel == .evmSelfDestruct (k 0)
#guard (HTerm.revertBareWord (v 1)).skel == .evmSelfDestruct (v 1)
#guard (HTerm.returnWord (k 0)).skel.args == [k 0] && (HTerm.revertBareWord (v 1)).skel.args == [v 1]
-- `wfH` types the operand: width 256.
#guard rs (main1 [] (.returnWord (k 0))) == []
#guard rs (main1 [] (.revertBareWord (k 0))) == []
#guard rs (main1 [⟨[(1, .ptr i256)], .base (.alloca i256)⟩] (.returnWord (v 1))) == []
#guard rs (main1 [] (.returnWord (.imm 32 1))) == ["operandType"]
#guard rs (main1 [] (.revertBareWord (.imm 8 1))) == ["operandType"]
#guard rs (main1 [] (.returnWord (k (2 ^ 256)))) == ["imm"]
#guard rs (main1 [] (.revertBareWord (v 9))) == ["dominance", "undeclared"]

/-! ## The header's fixed memory limit -/

/-- A module of one function, after the header lines `hdr`. -/
def withHeader (hdr : List String) : String :=
  "\n".intercalate (hdr ++ ["", prog "        evm_stop;\n"])

def tgt : String := "target = \"evm-ethereum-osaka\""

/-- The limit H's reader reads from the text, `none` for an error. -/
def limitOf (text : String) : Option (Option Nat) := (Parse.parseModule text).toOption.map (·.fixedLimit)

/-- The machine IR's reader reads the text. -/
def machineReads (text : String) : Bool := (Fe.Sonatina.Parse.parseModule text).toOption.isSome

-- Declared limits, after the `target` line, in hex as `ModuleWriter` prints them, or in decimal.
#guard limitOf (withHeader [tgt, "evm_fixed_memory_limit = 0x0"]) == some (some 0)
#guard limitOf (withHeader [tgt, "", "evm_fixed_memory_limit = 0x0"]) == some (some 0)
#guard limitOf (withHeader [tgt, "evm_fixed_memory_limit = 0"]) == some (some 0)
#guard limitOf (withHeader [tgt, "evm_fixed_memory_limit = 0x20"]) == some (some 32)
#guard limitOf (withHeader [tgt, "evm_fixed_memory_limit = 0xA0"]) == some (some 160)
#guard limitOf (withHeader [tgt, "evm_fixed_memory_limit = 4096"]) == some (some 4096)
-- No declaration.
#guard limitOf (withHeader [tgt]) == some none
#guard limitOf (prog "        evm_stop;\n") == some none
-- Both readers read these.
#guard [[tgt, "evm_fixed_memory_limit = 0x0"], [tgt, "evm_fixed_memory_limit = 0"],
  [tgt, "evm_fixed_memory_limit = 0x20"], [tgt]].all (machineReads ∘ withHeader)

/-- Header lines both readers reject. -/
def badHeaders : List (List String) :=
  [-- Malformed values and lines.
   [tgt, "evm_fixed_memory_limit = 0x"], [tgt, "evm_fixed_memory_limit = 0xg"],
   [tgt, "evm_fixed_memory_limit = 0X20"], [tgt, "evm_fixed_memory_limit = -1"],
   [tgt, "evm_fixed_memory_limit = 1_0"], [tgt, "evm_fixed_memory_limit = 0x0;"],
   [tgt, "evm_fixed_memory_limit = 0x0 0x0"], [tgt, "evm_fixed_memory_limit 0x0"],
   [tgt, "evm_fixed_memory_limit ="], [tgt, "evm_fixed_memory_limits = 0x0"],
   -- Elsewhere than right after the `target` line, or twice.
   ["evm_fixed_memory_limit = 0x0", tgt], ["evm_fixed_memory_limit = 0x0"],
   [tgt, "evm_fixed_memory_limit = 0x0", "evm_fixed_memory_limit = 0x0"],
   [tgt, "type @s = {i256};", "evm_fixed_memory_limit = 0x0"]]

#guard badHeaders.all fun h => limitOf (withHeader h) == none && !machineReads (withHeader h)
-- After a function, and in a function.
#guard limitOf (withHeader [tgt] ++ "evm_fixed_memory_limit = 0x0\n") == none
#guard !machineReads (withHeader [tgt] ++ "evm_fixed_memory_limit = 0x0\n")
#guard limitOf (prog "        evm_fixed_memory_limit = 0x0;\n        evm_stop;\n") == none
#guard !machineReads (prog "        evm_fixed_memory_limit = 0x0;\n        evm_stop;\n")

/-! ## The readers are strict

Both readers (H's and the machine IR's) read what a text declares or reject it: a function, type,
global, object, section, embed or block named twice; a `target` other than the corpus's, or not
first; a `declare`; a struct type, a function header, a global or an enum in a form the corpus does
not have, an enum left open, with no variant or a variant twice; an object section with an
`include` or without exactly one `entry`; a statement without its `;` once, or with an `=` and no
value before it; an immediate that is not an integer of its type's range as the writer prints it; a
symbol, callee or name that is not its sigil and an identifier; a `@name` that is not an
identifier; a snapshot of a function with anything else in it; and, in a section's text, a
`sym_addr` of a global it does not declare, no `target`, an object, a struct field of a type it
does not declare, or a function that names an enum, a struct that holds one, or a name that is not
a struct of the text.  Each rejection has the text it rejects, with the error it is rejected for,
and the same text without the fault, which reads. -/

/-- The error of a read, `none` if it read. -/
def errOf {α : Type} (r : Except String α) : Option String := match r with
  | .ok _ => none
  | .error e => some e

/-- The error contains `sub`. -/
def hasSub (e : Option String) (sub : String) : Bool := match e with
  | some e => (e.splitOn sub).length > 1
  | none => false

/-- Both readers read the text of a module. -/
def readsBoth (text : String) : Bool :=
  (errOf (Parse.parseModule text)).isNone && (errOf (Fe.Sonatina.Parse.parseModule text)).isNone

/-- Both readers reject the text, with an error that contains `sub`. -/
def rejectsBoth (text sub : String) : Bool :=
  hasSub (errOf (Parse.parseModule text)) sub &&
    hasSub (errOf (Fe.Sonatina.Parse.parseModule text)) sub

/-- Both readers reject the text with exactly this error. -/
def rejectsExactly (text err : String) : Bool :=
  errOf (Parse.parseModule text) == some err &&
    errOf (Fe.Sonatina.Parse.parseModule text) == some err

/-- Each `(line, sub)`: both readers reject the text `mk line`, with an error that contains `sub`,
    the reason the line is there for. -/
def rejectsAll (mk : String → String) (cases : List (String × String)) : Bool :=
  cases.all fun (l, sub) => rejectsBoth (mk l) sub

/-- Both readers read the text of a section's module (`parseSectionModule`). -/
def readsSection (text : String) : Bool :=
  (errOf (Parse.parseSectionModule text)).isNone &&
    (errOf (Fe.Sonatina.Parse.parseSectionModule text)).isNone

/-- Both readers reject the text of a section's module, with an error that contains `sub`. -/
def rejectsSection (text sub : String) : Bool :=
  hasSub (errOf (Parse.parseSectionModule text)) sub &&
    hasSub (errOf (Fe.Sonatina.Parse.parseSectionModule text)) sub

/-- H reads the text of a section's module, the machine IR's reader rejects it with `sub`: an enum
    is H's (`Parse.parseSectionModule` keeps the declarations), not the machine IR's. -/
def readsHOnly (text sub : String) : Bool :=
  (errOf (Parse.parseSectionModule text)).isNone &&
    hasSub (errOf (Fe.Sonatina.Parse.parseSectionModule text)) sub

/-- A function of that name that stops. -/
def fn (name : String) : String := prog "        evm_stop;\n" |>.replace "%main" s!"%{name}"

/-- The lines of a module: the header lines, then the items. -/
def modText (hdr items : List String) : String := "\n".intercalate (hdr ++ items)

-- A function twice (`func?` finds the first); two of different names, and a type twice.
#guard readsBoth (modText [tgt] [fn "a", fn "b"])
#guard rejectsBoth (modText [tgt] [fn "a", fn "a"]) "a function twice"
#guard readsBoth (modText [tgt, "type @s = {i256};", "type @t = {i256};"] [fn "a"])
#guard rejectsBoth (modText [tgt, "type @s = {i256};", "type @s = {i256, i256};"] [fn "a"])
  "a type twice"

-- The target: the corpus's, with the `;` older writers end it with, or none (a function's text).
#guard readsBoth (modText [tgt] [fn "a"])
#guard readsBoth (modText [tgt ++ ";"] [fn "a"])
#guard readsBoth (modText [] [fn "a"])
#guard ["target = \"evm-ethereum-cancun\"", "target = \"evm-ethereum-osaka\" x",
  "target = \"evm-ethereum-osaka\";;", "target = evm-ethereum-osaka",
  "targets = \"evm-ethereum-osaka\"", "target"].all fun t =>
    rejectsBoth (modText [t] [fn "a"]) "unsupported target"
-- Not first, or twice.
#guard rejectsBoth (modText [tgt, tgt] [fn "a"]) "not the module's first"
#guard rejectsBoth (modText [tgt, "type @s = {i256};", tgt] [fn "a"]) "not the module's first"
#guard rejectsBoth (modText ["type @s = {i256};", tgt] [fn "a"]) "not the module's first"
#guard rejectsBoth (modText [tgt] [fn "a", tgt]) "not the module's first"
#guard rejectsBoth (modText [tgt, "evm_fixed_memory_limit = 0x0", tgt] [fn "a"]) "not the module's first"
-- A section's text starts with it.
#guard readsSection (modText [tgt] [fn "a"])
#guard readsSection (modText [tgt ++ ";", "evm_fixed_memory_limit = 0x0"] [fn "a"])
#guard rejectsSection (modText [] [fn "a"]) "target line"
#guard rejectsSection (modText ["evm_fixed_memory_limit = 0x0"] [fn "a"]) "target line"

-- `declare`: no text of the corpus has one.  A call of a function the text does not define reads
-- (`wfH` rejects it: `callSig`), so a `declare` would have read as a call of nothing.
def decl : String := "declare external %f(i256) -> i256;"
#guard rejectsBoth (modText [tgt, decl] [fn "a"]) "declare is not supported"
#guard rejectsBoth (modText [tgt] [fn "a", decl]) "declare is not supported"
#guard rejectsBoth (modText [tgt, "type @s = {i256};", decl] [fn "a"]) "declare is not supported"
#guard readsBoth (modText [tgt] [prog "        v1.i256 = call %f 1.i256;\n        evm_stop;\n"])
#guard rs (obj (modText [tgt] [prog "        v1.i256 = call %f 1.i256;\n        evm_stop;\n"])).runtime
  == ["callSig"]

-- Globals: `global private const T $name = init;` of a type, once.
def g1 : String := "global private const [i64; 2] $g = [1, 2];"
def g2 : String := "global private const [[i256; 2]; 2] $h = [[2, 0], [0, 0]];"
-- Of a struct type, with braces: the corpus has these, nested.  The initializer is of the type
-- (`GInit.fits`), so the struct types are declared.
def gTypes : List String :=
  ["type @a = {i64};", "type @z = {};", "type @s = {@a, [i64; 2], i64, @z};", "type @t = {i64, @a};"]
def g3 : String := "global private const @s $k = {{1}, [2, 3], -4, {}};"
def g4 : String := "global private const [@t; 2] $m = [{1, {2}}, {3, {4}}];"
#guard readsBoth (modText ([tgt] ++ gTypes ++ [g1, g2, g3, g4]) [fn "a"])
#guard rejectsBoth (modText [tgt, g1, g1] [fn "a"]) "a global twice"
#guard rejectsBoth (modText [tgt, g1, "global private const [i64; 2] $g = [3, 4];"] [fn "a"])
  "a global twice"
#guard rejectsAll (fun l => modText [tgt, l] [fn "a"])
  [("global public const [i64; 2] $g = [1, 2];", "unsupported global"),
   ("global private mut [i64; 2] $g = [1, 2];", "unsupported global"),
   ("global private const [i64; 2] g = [1, 2];", "unsupported global"),
   ("global private const [i64; 2] $g [1, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [1, 2] x;", "unsupported global"),
   ("global private const $g = [1, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = ;", "unsupported global"),
   ("global private const [i64; 2] $g = 5;", "unsupported global"),
   ("global private const [i64; 2] $g = [1, 2, 3];", "unsupported global"),
   ("global private const [i64; 2] $g = [1, 2};", "unsupported global"),
   ("global private const [i64; 2] $g = {1, 2];", "unsupported global"),
   -- the name is the sigil and an identifier
   ("global private const [i64; 2] $ = [1, 2];", "expected $name"),
   ("global private const [i64; 2] $g=[1, 2];", "expected $name"),
   ("global private const [i64; 2] $a-b = [1, 2];", "expected $name"),
   ("global private const [i64; 2] $1a = [1, 2];", "expected $name"),
   -- a type the reader knows, with its brackets closed
   ("global private const i7 $g = [1, 2];", "unknown type"),
   ("global private const [i64; 2} $g = [1, 2];", "bad array type"),
   ("global private const [i64; 2 $g = [1, 2];", "bad array type"),
   -- the `;` once
   ("global private const [i64; 2] $g = [1, 2]", "unsupported global"),
   ("global private const [i64; 2] $g = [1, 2];;", "unsupported global")]
-- A `sym_addr` or `sym_size` of a `$name` names a global the section's text declares; other
-- symbols are not globals.  A function's text alone cannot be asked.
def symUse (op sym : String) : String := prog s!"        v1.i256 = {op} {sym};\n        evm_stop;\n"
#guard readsSection (modText [tgt, g1] [symUse "sym_addr" "$g"])
#guard readsSection (modText [tgt, g1] [symUse "sym_size" "$g"])
#guard readsSection (modText [tgt, g1] [symUse "sym_addr" "%main"])
#guard readsSection (modText [tgt, g1] [symUse "sym_addr" "&embedded"])
#guard readsSection (modText [tgt, g1] [symUse "sym_addr" "."])
#guard rejectsSection (modText [tgt, g1] [symUse "sym_addr" "$h"]) "is not a global of the module"
#guard rejectsSection (modText [tgt, g1] [symUse "sym_size" "$h"]) "is not a global of the module"
#guard rejectsSection (modText [tgt] [symUse "sym_addr" "$g"]) "is not a global of the module"
#guard readsBoth (symUse "sym_addr" "$g")
-- A symbol is the sigil and an identifier, or `.`, and nothing after it.
#guard ["$", "%", "&", "$g@e", "$a-b", "$1a", "g", "$g.h", "%f-g", "$$g", ".g"].all fun s =>
  rejectsBoth (symUse "sym_addr" s) "expected a symbol" &&
    rejectsBoth (symUse "sym_size" s) "expected a symbol"
#guard hasSub (errOf (Fe.Sonatina.Parse.symbol "$g;")) "expected a symbol"
#guard rejectsBoth (symUse "sym_addr" "$g;") "more than one `;`"
-- The same for the callee of a `call` and the function of a `get_function_ptr`.
def callText (line : String) : String := prog s!"        v1.i256 = {line};\n        evm_stop;\n"
#guard readsBoth (callText "call %main")
#guard readsBoth (callText "call %main 1.i256")
#guard readsBoth (callText "get_function_ptr %main")
#guard ["call %", "call f", "call $f", "call %f-g", "call %f@e", "get_function_ptr %",
  "get_function_ptr f", "get_function_ptr $f", "get_function_ptr %f-g"].all fun c =>
    rejectsBoth (callText c) "expected %name"

-- Enums: `type @e = enum {`, one variant `#name,` or `#name(T),` a line, `};`.  Nothing of one is
-- kept, but a line that is not a variant, or an enum left open, is not skipped.
def enumOf (name : String) (body : List String) : List String :=
  [s!"type @{name} = enum \{"] ++ body ++ ["};"]
#guard readsBoth (modText (tgt :: enumOf "e"
  ["#a,", "#b(i256),", "#c([i256; 2]),", "#d(objref<@s>),", "#e(@s),"]) [fn "a"])
#guard readsBoth (modText (tgt :: "type @s = {i256};" :: enumOf "e" ["#a,"]) [fn "a"])
#guard rejectsBoth (modText (tgt :: "type @s = {i256};" :: enumOf "s" ["#a,"]) [fn "a"]) "a type twice"
#guard rejectsBoth (modText (tgt :: enumOf "e" ["#a,"] ++ enumOf "e" ["#b,"]) [fn "a"]) "a type twice"
-- Left open: it would take the functions after it.
#guard rejectsBoth (modText [tgt, "type @e = enum {", "#a,"] []) "unterminated enum"
#guard rejectsBoth (modText [tgt, "type @e = enum {", "#a,"] [fn "a"]) "bad enum variant"
-- Not variants, among them a function that the enum would have taken in.
#guard ["#a", "a,", "#,", "#(i256),", "#a(i256,", "#a(i256) x,", "#a b,", "func private %main() {",
  "evm_stop;", "}"].all fun l =>
    rejectsBoth (modText (tgt :: enumOf "e" [l]) [fn "a"]) "bad enum variant"
-- Or a payload of no type.
#guard rejectsAll (fun l => modText (tgt :: enumOf "e" [l]) [fn "a"])
  [("#a(i7),", "unknown type"), ("#a(x),", "unsupported type x"),
   ("#a(@),", "bad struct type"), ("#a(@a-b),", "bad struct type")]
#guard rejectsExactly (modText (tgt :: enumOf "e" ["#a(),"]) [fn "a"]) "unsupported type "
-- H keeps a variant's fields, so it reads a payload of several types; the machine IR's reader reads one.
#guard (errOf (Parse.parseModule (modText (tgt :: enumOf "e" ["#a(i256, i256),", "#b(i8, [i256; 2], i1),"]) [fn "a"]))).isNone
#guard hasSub (errOf (Fe.Sonatina.Parse.parseModule (modText (tgt :: enumOf "e" ["#a(i256, i256),"]) [fn "a"])))
  "unknown type"
#guard rejectsBoth (modText (tgt :: enumOf "e" [fn "a"]) [fn "b"]) "bad enum variant"
-- One line, or a name without `@`.
#guard rejectsBoth (modText [tgt, "type @e = enum { #a, };"] [fn "a"]) "unsupported enum declaration"
#guard rejectsBoth (modText [tgt, "type e = enum {", "#a,", "};"] [fn "a"]) "bad enum name"
-- A name that is an identifier, variants of identifiers named once each, and an enum that has one.
#guard readsBoth (modText [tgt, "type @e1 = enum {", "#a,", "};"] [fn "a"])
#guard ["type @e-1 = enum {", "type @ = enum {", "type @1e = enum {", "type @e.f = enum {"].all fun l =>
  rejectsBoth (modText [tgt, l, "#a,", "};"] [fn "a"]) "bad enum name"
#guard readsBoth (modText (tgt :: enumOf "e" ["#a,", "#b,", "#c,"]) [fn "a"])
#guard readsBoth (modText (tgt :: enumOf "e" ["#a(i256),", "#b(i256),"]) [fn "a"])
#guard rejectsBoth (modText (tgt :: enumOf "e" ["#a,", "#b,", "#a,"]) [fn "a"]) "enum e: a variant twice"
#guard rejectsBoth (modText (tgt :: enumOf "e" ["#a,", "#a(i256),"]) [fn "a"]) "enum e: a variant twice"
#guard rejectsBoth (modText (tgt :: enumOf "e" []) [fn "a"]) "enum e has no variant"
#guard rejectsBoth (modText (tgt :: enumOf "e" ["#1a,"]) [fn "a"]) "bad enum variant"
-- The enum `@e-1` and a function that names it, which a name read up to the `-` took for `@e`
-- (review 41): neither the declaration nor the use reads.
def escapeText (ename header : String) : String :=
  modText ([tgt] ++ enumOf ename ["#a,"]) [s!"{header}\n    block0:\n        evm_stop;\n}\n"]
#guard rejectsSection (escapeText "e-1" "func private %f(v0.*@e-1) {") "bad enum name"
#guard rejectsSection (escapeText "e" "func private %f(v0.*@e-1) {") "bad struct type"
#guard readsHOnly (escapeText "e" "func private %f(v0.*@e) {") "holds an enum"
#guard readsSection (escapeText "e" "func private %f(v0.*i256) {")

-- Objects and sections: an object or a section of an object named twice (`find?` finds the
-- first).  The text is the object declarations of `ir`.
def objectsText (objs : List String) : List String := objs.flatMap fun o =>
  [s!"object @{o} \{", "section init {", "entry %main;", "}", "section runtime {", "entry %main;",
   "}", "}"]
#guard (errOf (Fe.Sonatina.Parse.parseLines (objectsText ["o", "p"]))).isNone
#guard hasSub (errOf (Fe.Sonatina.Parse.parseLines (objectsText ["o", "o"]))) "an object twice"
#guard (errOf (Fe.Sonatina.Parse.parseLines
  ["object @o {", "section init {", "entry %main;", "}", "section runtime {", "entry %main;", "}",
   "}"])).isNone
#guard hasSub (errOf (Fe.Sonatina.Parse.parseLines
  ["object @o {", "section init {", "entry %main;", "}", "section init {", "entry %main;", "}",
   "}"])) "a section twice"


-- Object sections: one `entry %f;`, embeds `embed .section as &name;`, each ending in a `;`, and
-- no `include`.  The text is the object declarations of `ir`; an embed's symbol keeps its `&`, as
-- the section's symbol table has it.
/-- An object whose `init` section has these directives, and a `runtime` section. -/
def initObj (directives : List String) : List String :=
  ["object @o {", "section init {"] ++ directives ++ ["}", "section runtime {", "entry %main;", "}", "}"]
def objErr (directives : List String) : Option String :=
  errOf (Fe.Sonatina.Parse.parseLines (initObj directives))
#guard (Fe.Sonatina.Parse.parseLines (initObj ["entry %a;", "embed .runtime as &rt;"])).toOption.map (·.2)
  == some [⟨"o", [⟨"init", "a", [("&rt", "runtime")]⟩, ⟨"runtime", "main", []⟩]⟩]
#guard (objErr ["entry %a;", "embed .runtime as &rt;", "embed .init as &it;"]).isNone
#guard hasSub (objErr ["entry %a;", "include %f;"]) "include is not supported"
#guard hasSub (objErr ["include %f;", "entry %a;"]) "include is not supported"
-- A second `entry` (the last would win), none, or an embed name twice.
#guard hasSub (objErr ["entry %a;", "entry %b;"]) "a second entry"
#guard hasSub (objErr ["entry %a;", "embed .runtime as &rt;", "entry %a;"]) "a second entry"
#guard hasSub (objErr []) "has no entry"
#guard hasSub (objErr ["embed .runtime as &rt;"]) "has no entry"
#guard hasSub (objErr ["entry %a;", "embed .runtime as &rt;", "embed .runtime as &rt;"]) "an embed twice"
#guard hasSub (objErr ["entry %a;", "embed .runtime as &rt;", "embed .init as &rt;"]) "an embed twice"
-- The sigils: `%` of the entry, `&` of the embed, `.` of the embedded section, `@` of the object.
#guard [("entry a;", "expected %name"), ("entry &a;", "expected %name"), ("entry $a;", "expected %name"),
  ("entry @a;", "expected %name"), ("entry .a;", "expected %name"), ("entry %;", "expected %name"),
  ("entry %a-b;", "expected %name"), ("entry %1a;", "expected %name"),
  ("entry % a;", "unsupported section directive"), ("entry %a %b;", "unsupported section directive"),
  ("entry;", "unsupported section directive")].all fun (d, sub) => hasSub (objErr [d]) sub
#guard [("embed .runtime as rt;", "expected &name"), ("embed .runtime as %rt;", "expected &name"),
  ("embed .runtime as $rt;", "expected &name"), ("embed .runtime as .rt;", "expected &name"),
  ("embed .runtime as &;", "expected &name"), ("embed .runtime as &r-t;", "expected &name"),
  ("embed runtime as &rt;", "expected .name"), ("embed %runtime as &rt;", "expected .name"),
  ("embed &runtime as &rt;", "expected .name"), ("embed . as &rt;", "expected .name"),
  ("embed @o.runtime as &rt;", "expected .name"),
  ("embed .runtime &rt;", "unsupported section directive"),
  ("embed .runtime as &rt &st;", "unsupported section directive")].all fun (d, sub) =>
    hasSub (objErr ["entry %a;", d]) sub
-- A directive ends in one `;`, and is one of these.
#guard [("entry %a", "without `;`"), ("entry %a;;", "expected %name"), ("entry %a; x", "without `;`"),
  ("data $g;", "unsupported section directive"), ("x", "without `;`")].all fun (d, sub) =>
    hasSub (objErr [d]) sub
#guard hasSub (objErr ["entry %a;", "embed .runtime as &rt"]) "without `;`"
#guard (objErr ["entry %a;"]).isNone
#guard [("object o {", "expected @name"), ("object %o {", "expected @name"),
  ("object @ {", "expected @name"), ("object @o-p {", "expected @name"),
  ("object $o {", "expected @name"), ("object @o x {", "bad object")].all fun (o, sub) =>
    hasSub (errOf (Fe.Sonatina.Parse.parseLines [o, "section init {", "entry %main;", "}", "}"])) sub
#guard hasSub (errOf (Fe.Sonatina.Parse.parseLines
  ["object @o {", "section %init {", "entry %main;", "}", "}"])) "bad section name"
-- A section's text declares no object (H's reader has no object to read).
#guard readsSection (modText [tgt] [fn "a"])
#guard hasSub (errOf (Fe.Sonatina.Parse.parseSectionModule
  (modText [tgt] (fn "a" :: objectsText ["o"])))) "declares the object"
#guard hasSub (errOf (Parse.parseSectionModule (modText [tgt] (fn "a" :: objectsText ["o"]))))
  "unsupported declaration"

-- Two symbols of a name are in a section's symbol table, in the sidecar: `S13Tests`.

/-- A module of one function that stops, with this header line. -/
def funcText (header : String) : String :=
  s!"{tgt}\n{header}\n    block0:\n        evm_stop;\n}\n"

/-- A section's text with an enum `e`; the structs `h`, `p`, `a`, `o` and `c` that hold it, as a
    field, under a pointer, in an array and under an `objref` and a `constref`; `n` that holds `h`;
    `s` and `e2` (a name that starts with the enum's) that hold none; and a function with this
    header and body. -/
def enumSection (header : String) (body := "        evm_stop;\n") : String :=
  modText ([tgt, "type @s = {i256};", "type @h = {@e};", "type @p = {*@e};", "type @a = {[@e; 2]};",
    "type @n = {@h};", "type @e2 = {i256};", "type @o = {objref<@e>};", "type @c = {constref<@e>};"]
      ++ enumOf "e" ["#a,"]) [s!"{header}\n    block0:\n{body}}\n"]

-- Array types: the closing `]`, where the type ends.
#guard ["[i64; 2]", "[[i64; 2]; 3]", "*[@s; 1]", "objref<[i8; 4]>"].all fun t =>
  (Fe.Sonatina.Parse.parseTy t).toOption.isSome
#guard (Fe.Sonatina.Parse.parseTy "[i64; 2]").toOption == some (Ty.array (Ty.int 64) 2)
#guard ["[i64; 2", "[i64; 2}", "[i64; 2)", "[i64; 2]x", "[i64; 2];", "[[i64; 2]; 3", "[[i64; 2]; 3}",
  "[i64; ]", "[i64]", "["].all fun t => hasSub (errOf (Fe.Sonatina.Parse.parseTy t)) "bad array type"
#guard errOf (Fe.Sonatina.Parse.parseTy "[; 2]") == some "unsupported type "
#guard rejectsBoth (modText [tgt, "global private const [i64; 2} $g = [1, 2];"] [fn "a"]) "bad array type"
#guard rejectsBoth (modText [tgt, "type @e = enum {", "#a([i64; 2}),", "};"] [fn "a"]) "bad array type"
#guard rejectsBoth (funcText "func private %f(v0.[i64; 2}) {") "bad function header"
-- The name after `@` is an identifier, which ends where the type does: nothing that follows it
-- (`}`, `]; [`, `><`, `-`) is part of the name (review 41).
#guard ["@s", "*@s", "[@s; 2]", "objref<@s>", "constref<[@s_1; 2]>", "@_a1", "**@S2"].all fun t =>
  (Fe.Sonatina.Parse.parseTy t).toOption.isSome
#guard (Fe.Sonatina.Parse.parseTy "objref<@s>").toOption == some (Ty.objRef (Ty.struct "s"))
#guard ["@", "*@", "@a-b", "@1a", "@a b", "@a}", "@a]; [i64", "[@a]; [i64; 2]", "objref<@a><@b>",
  "constref<@a>>", "@e-1", "[@; 2]"].all fun t =>
    hasSub (errOf (Fe.Sonatina.Parse.parseTy t)) "bad struct type"

/-! Struct types, function headers, blocks -/

-- A struct type: `type @name = {T, …};`, and nothing else on the line.
#guard readsBoth (modText [tgt, "type @s = {i256, [i64; 2], *@s, @t};", "type @t = {};",
  "type @u = {i256};"] [fn "a"])
#guard (Fe.Sonatina.Parse.parseModule (modText [tgt, "type @s = {i256, *@s};", "type @t = {};"] [fn "a"])).toOption.map
  (·.structs) == some [("s", [Ty.int 256, Ty.ptr (Ty.struct "s")]), ("t", [])]
#guard rejectsAll (fun l => modText [tgt, l] [fn "a"])
  [("type @s = packed {i256};", "unsupported type declaration"),
   ("type @s = <{i256}>;", "unsupported type declaration"),
   ("type s = {i256};", "expected @name"), ("type @ = {i256};", "expected @name"),
   ("type @s-t = {i256};", "expected @name"), ("type @e-1 = {i256};", "expected @name"),
   ("type @s {i256};", "unsupported type declaration"),
   ("type @s = {i256}", "unsupported type declaration"),
   ("type @s = {i256} align(8);", "unsupported type declaration"),
   ("type @s = {i256};;", "unsupported type declaration"),
   ("type @s = {i256}; x", "unsupported type declaration"),
   ("type @s x = {i256};", "unsupported type declaration"),
   ("type @s = x {i256};", "unsupported type declaration"),
   ("type @s = {i256, i7};", "unknown type i7"),
   ("type @s = {i256;", "unsupported type declaration"),
   ("type @s = {i256}};", "unknown type i256}"),
   ("type @s = {{i256}};", "unsupported type {i256}"),
   ("type @s = = {i256};", "unsupported type declaration"),
   ("type @s = {i256} = {i256};", "unsupported type declaration"),
   ("type @s;", "unsupported type declaration"), ("type", "unsupported declaration"),
   -- a field whose name runs on (review 41): `parseTy` took everything after the `@`
   ("type @s = {@a} garbage {i256};", "bad struct type"), ("type @s = {@};", "bad struct type"),
   ("type @s = {[@a]; [i64; 2]};", "bad struct type"),
   ("type @s = {objref<@a><@b>};", "bad struct type")]
-- An empty field is a type of no name.
#guard ["type @s = {i256, };", "type @s = {, i256};", "type @s = {i256,, i256};"].all fun l =>
  rejectsExactly (modText [tgt, l] [fn "a"]) "unsupported type "

-- A function header: the hints and linkage, the parameters with their attributes, the returns.
#guard ["func private %f() {", "func private %f(v0.i256) -> i256 {",
  "func inline(always) private %f() {", "func inline(never) private %f(v0.i256, v1.i1) {",
  "func private %f(noalias v0.*@s, noalias nocapture readonly v1.objref<[i64; 2]>, nocapture v2.objref<i256>) -> (i256, i1) {",
  "func private %f() -> @s {", "func private %f(v0.[i64; 2]) -> [i64; 2] {",
  "func private %f(v0.i256) -> (i256, i256, i256) {", "func private %f( v0.i256 , v1.i256 ) -> i256 {"].all
    fun h => readsBoth (funcText h)
#guard (Fe.Sonatina.Parse.parseModule (funcText
  "func inline(never) private %f(noalias v0.i256, noalias nocapture readonly v1.*i1) -> (i256, i1) {")).toOption.map
  (·.funcs.map fun f => (f.name, f.params, f.rets)) ==
  some [("f", [(0, Ty.int 256), (1, Ty.ptr (Ty.int 1))], [Ty.int 256, Ty.int 1])]
-- Hints and linkage the corpus does not have (every function of it is `private`), or none.
#guard ["func %f() {", "func public %f() {", "func external %f() {", "func inline private %f() {",
  "func cold private %f() {", "func inline(always) inline(never) private %f() {",
  "func inline(sometimes) private %f() {", "func inline() private %f() {", "func foo private %f() {",
  "func inline(always) %f() {"].all fun h =>
    rejectsBoth (funcText h) "unsupported function hints or linkage"
-- Or after the linkage, where the name is.
#guard [("func private inline(always) %f() {", "expected %name"),
  ("func private private %f() {", "bad function header"), ("func private cold %f() {", "bad function header"),
  ("func private public %f() {", "bad function header")].all fun (h, sub) =>
    rejectsBoth (funcText h) sub
-- A name that is not an identifier.
#guard [("func private f() {", "expected %name"), ("func private %() {", "expected %name"),
  ("func private %f-g() {", "expected %name"), ("func private %1f() {", "expected %name"),
  ("func private %f g() {", "bad function header"), ("func private %f.g() {", "expected %name"),
  ("func private %$f() {", "expected %name"), ("func private &f() {", "expected %name")].all
    fun (h, sub) => rejectsBoth (funcText h) sub
-- Parameters: `v<id>.T` each, one attribute word at most each of `noalias`, `nocapture`,
-- `readonly`, in that order, comma between.
#guard [("func private %f(i256) {", "expected a value declaration"),
  ("func private %f(v0.i256 v1.i256) {", "unsupported parameter attributes"),
  ("func private %f(v0.i256,) {", "empty parameter"), ("func private %f(,v0.i256) {", "empty parameter"),
  ("func private %f(v0.i256,, v1.i256) {", "empty parameter"),
  ("func private %f(byval v0.i256) {", "unsupported parameter attributes"),
  ("func private %f(nocapture noalias v0.i256) {", "unsupported parameter attributes"),
  ("func private %f(noalias noalias v0.i256) {", "unsupported parameter attributes"),
  ("func private %f(readonly nocapture v0.i256) {", "unsupported parameter attributes"),
  ("func private %f(noalias) {", "expected a value declaration"),
  ("func private %f(x v0.i256) {", "unsupported parameter attributes"),
  ("func private %f(v0.i256 {", "bad function header"),
  ("func private %f(v0.i7) {", "unknown type i7"),
  ("func private %f(w0.i256) {", "expected a value declaration"),
  ("func private %f(v0.i256 = 1.i256) {", "unsupported parameter attributes"),
  ("func private %f((v0.i256)) {", "unsupported parameter attributes"),
  ("func private %f(v0.i256))) {", "bad return types")].all fun (h, sub) =>
    rejectsBoth (funcText h) sub
-- A parameter without a type.
#guard rejectsExactly (funcText "func private %f(v0) {") "unsupported type "
-- Returns: none, `-> T` or `-> (T, T, …)` of two or more, then `{`, which ends the line.
#guard ["func private %f() -> {", "func private %f() -> i256 i256 {", "func private %f() -> (i256) {",
  "func private %f() -> (i256, i256 {", "func private %f() -> i256, i256 {",
  "func private %f() -> i256 -> i256 {", "func private %f() -> (i256, ) {", "func private %f() i256 {",
  "func private %f() -> () {", "func private %f() -> (i256 i256) {",
  "func private %f() -> ((i256, i256), i256) {", "func private %f()", "func private %f() -> i256",
  "func private %f() { x", "func private %f() {{", "func private %f() }", "func private %f() {;"].all fun h =>
    rejectsBoth (funcText h) "bad return types"
#guard rejectsBoth (funcText "func private %f() -> i7 {") "unknown type i7"

-- A block id twice in a function (`block?` finds the first).
def blocksText (last : Nat) : String :=
  modText [tgt] [s!"func private %f() \{\n    block0:\n        jump block1;\n    block1:\n        jump block{last};\n    block{last}:\n        evm_stop;\n}\n"]
#guard readsBoth (blocksText 2)
#guard rejectsBoth (blocksText 1) "function f: a block twice"
#guard rejectsBoth (blocksText 0) "function f: a block twice"

-- A function that names an enum, or a struct that holds one, in a section's text: in a
-- parameter, a return, a phi, a result or an instruction, at the type itself or under a pointer,
-- an array or a reference.  The enum and structs that hold it may be declared and unused.
#guard readsSection (enumSection "func private %f() {")
#guard readsSection (enumSection "func private %f(v0.@s, v1.*@s, v2.[@s; 2]) -> (@s, *@s) {")
-- `@e2` is not `@e`: a name that starts with the enum's is a struct of its own.
#guard readsSection (enumSection "func private %f(v0.@e2, v1.*@e2, v2.[@e2; 2]) -> (@e2, objref<@e2>) {")
#guard ["func private %f(v0.@e) {", "func private %f(v0.*@e) {", "func private %f(v0.[@e; 2]) {",
  "func private %f(v0.objref<@e>) {", "func private %f(v0.constref<@e>) {",
  "func private %f(v0.@h) {", "func private %f(v0.*@p) {", "func private %f(v0.@a) {",
  "func private %f(v0.[@n; 3]) {", "func private %f(v0.*[*@h; 2]) {", "func private %f() -> @e {",
  "func private %f() -> *@e {", "func private %f() -> (i256, *@h) {",
  -- a struct with a field `objref<@e>` or `constref<@e>` holds the enum too
  "func private %f(v0.@o) {", "func private %f(v0.@c) {", "func private %f(v0.*@o) {",
  "func private %f(v0.[@c; 2]) {", "func private %f(v0.objref<@o>) {",
  "func private %f() -> constref<@c> {"].all fun h =>
    readsHOnly (enumSection h) "holds an enum"
#guard ["        v1.*@e = phi (0.i256 block0);\n        evm_stop;\n",
  "        v1.*@e = alloca i256;\n        evm_stop;\n", "        v1.@h = alloca i256;\n        evm_stop;\n",
  "        v1.*i256 = alloca @e;\n        evm_stop;\n", "        v1.*i256 = alloca [@n; 2];\n        evm_stop;\n",
  "        v1.i256 = mload v0 *@e;\n        evm_stop;\n", "        mstore v0 v0 @p;\n        evm_stop;\n",
  "        v1.i256 = ptr_to_int v0 *@a;\n        evm_stop;\n"].all fun b =>
    readsHOnly (enumSection "func private %f(v0.i256) {" b) "holds an enum"
#guard readsSection (enumSection "func private %f(v0.i256) {"
  "        v1.*@s = alloca @s;\n        v2.i256 = mload v0 *@s;\n        evm_stop;\n")
-- Only a function's lines count: the enum's own variants, and the structs, name it.
#guard readsSection (modText ([tgt, "type @h = {@e};"] ++ enumOf "e" ["#a(@h),"]) [fn "a"])
-- A function names only structs of the text (review 41): `@Ghost`, which no `type` declares, is
-- not one, in each place a type is written.  The text is read, but for the name.
#guard ["func private %f(v0.@Ghost) {", "func private %f(v0.*@Ghost) {",
  "func private %f(v0.[@Ghost; 2]) {", "func private %f(v0.objref<@Ghost>) {",
  "func private %f() -> @Ghost {", "func private %f() -> (i256, *@Ghost) {",
  "func private %f(v0.@ghost) {"].all fun h =>
    rejectsSection (enumSection h) "which is not a struct of the text"
#guard ["        v1.*@Ghost = phi (0.i256 block0);\n        evm_stop;\n",
  "        v1.*i256 = alloca @Ghost;\n        evm_stop;\n",
  "        v1.i256 = mload v0 *@Ghost;\n        evm_stop;\n", "        mstore v0 v0 @Ghost;\n        evm_stop;\n",
  "        v1.i256 = ptr_to_int v0 *@Ghost;\n        evm_stop;\n"].all fun b =>
    rejectsSection (enumSection "func private %f(v0.i256) {" b) "which is not a struct of the text"
-- A field of a struct is a struct or an enum the text declares, wherever.
#guard readsSection (modText ([tgt, "type @s = {@t, *@t, [@t; 2], objref<@t>, @e};", "type @t = {i256};"]
  ++ enumOf "e" ["#a,"]) [fn "a"])
#guard ["type @s = {@ghost};", "type @s = {*@ghost};", "type @s = {[@ghost; 2]};",
  "type @s = {objref<@ghost>};", "type @s = {i256, constref<@ghost>};", "type @s = {@t};"].all fun l =>
    rejectsSection (modText [tgt, l] [fn "a"]) "does not declare"
-- `trunc_nuw` is H's own instruction (the machine IR's reader has none) and carries a type too.
def truncSection (ty : String) : String :=
  enumSection "func private %f(v0.i256) {" s!"        v1.i256 = trunc_nuw v0 {ty};\n        evm_stop;\n"
#guard (errOf (Parse.parseSectionModule (truncSection "i64"))).isNone
#guard (errOf (Parse.parseSectionModule (truncSection "@e2"))).isNone
#guard (errOf (Parse.parseSectionModule (truncSection "@e"))).isNone
#guard (errOf (Parse.parseSectionModule (truncSection "@h"))).isNone
#guard hasSub (errOf (Parse.parseSectionModule (truncSection "@Ghost"))) "which is not a struct of the text"

/-! Immediates and statements -/

/-- A function whose block has this statement, then stops. -/
def stmtText (line : String) : String := prog s!"        {line}\n        evm_stop;\n"
def immUse (word : String) : String := stmtText s!"v1.i256 = add {word} 1.i256;"
def immAst (word : String) : Option Operand := (Fe.Sonatina.Parse.parseOperand word).toOption

-- An immediate is `n.iN` as the writer prints it, `n` in decimal and in the range of `iN` read as
-- signed, held modulo `2 ^ N`.
#guard immAst "0.i1" == some (Operand.imm 1 0)
#guard immAst "1.i1" == some (Operand.imm 1 1)
#guard immAst "127.i8" == some (Operand.imm 8 127)
#guard immAst "-128.i8" == some (Operand.imm 8 128)
#guard immAst "-1.i8" == some (Operand.imm 8 255)
#guard immAst "5.i64" == some (Operand.imm 64 5)
#guard immAst "-1.i256" == some (Operand.imm 256 (2 ^ 256 - 1))
#guard immAst "v7" == some (Operand.var 7)
/-- The ends of each width's range: `i1` has `0` and `1`. -/
def immEnds : List String :=
  ["0.i1", "1.i1"] ++ [8, 16, 32, 64, 128, 256].flatMap fun b =>
    [s!"-{2 ^ (b - 1)}.i{b}", s!"{2 ^ (b - 1) - 1}.i{b}"]
/-- One past each end, and the unsigned spelling of a negative value (which Sonatina's parser reads
    modulo `2 ^ N` and its writer never prints); nothing is reduced. -/
def immPast : List String :=
  ["2.i1", "-1.i1"] ++ [8, 16, 32, 64, 128, 256].flatMap fun b =>
    [s!"{2 ^ (b - 1)}.i{b}", s!"-{2 ^ (b - 1) + 1}.i{b}", s!"{2 ^ b}.i{b}"]
#guard immEnds.all fun w => readsBoth (immUse w)
#guard immPast.all fun w => rejectsBoth (immUse w) "immediate out of range"
-- A type that is not an integer one (`parseTy` reads them, a `0.*i256` read as 256 bits and a
-- `5.@s` as none), a type spelled another way, and a number that is not the writer's.
#guard ["0.*i256", "5.@s", "1.unit", "0.[i64; 2]", "0.objref<i8>", "0.i7", "0.i2_56", "0.i0256",
  "0.", "0", "0.i256.i256", "0x10.i256", "-0.i256", "007.i256", "00.i256", "1_0.i256", "+1.i256",
  "--1.i256", "-.i256", ".i256", "1e3.i256", "٣.i256"].all fun w =>
    rejectsBoth (immUse w) "expected an operand"
-- In any instruction that takes an operand.
#guard readsBoth (stmtText "v2.i256 = select v1 -1.i256 5.i256;")
#guard rejectsBoth (stmtText "v2.i256 = select v1 -1.i256 256.i8;") "immediate out of range"

-- A statement ends in one `;`.
#guard readsBoth (stmtText "v1.i256 = add 1.i256 2.i256;")
#guard readsBoth (stmtText "(v1.i256, v2.i1) = uaddo 1.i256 2.i256;")
#guard ["v1.i256 = add 1.i256 2.i256;;", "v1.i256 = add 1.i256 2.i256;;;"].all fun s =>
  rejectsBoth (stmtText s) "more than one `;`"
#guard rejectsBoth (stmtText "v1.i256 = add 1.i256 2.i256") "without a `;`"
-- A terminator and a phi are statements too.
#guard rejectsBoth (prog "        evm_stop;;\n") "more than one `;`"
#guard rejectsBoth (prog "        evm_stop\n") "without a `;`"
#guard rejectsBoth (prog "        v2.i256 = phi (0.i256 block0);;\n        evm_stop;\n") "more than one `;`"
#guard readsBoth (prog "        v2.i256 = phi (0.i256 block0);\n        evm_stop;\n")
def jumpText (stmt : String) : String :=
  modText [tgt] [s!"func private %f() \{\n    block0:\n        {stmt}\n    block1:\n        evm_stop;\n}\n"]
#guard readsBoth (jumpText "jump block1;")
#guard rejectsBoth (jumpText "jump block1;;") "more than one `;`"
#guard rejectsBoth (jumpText "jump block1") "without a `;`"
#guard rejectsBoth (prog "        ;\n") "empty statement"
-- With an `=`, a statement declares a value.
#guard ["= evm_stop;", "() = evm_stop;", "(,) = evm_stop;"].all fun s =>
  rejectsBoth (prog s!"        {s}\n") "no value before it"
#guard rejectsBoth (stmtText "v1.i256 = ;") "empty statement"

-- A snapshot is functions only (`parseSnapshot`): no target, limit, type, enum, global, object or
-- `declare`, before or after its function.
def snapErr (text : String) : Option String × Option String :=
  (errOf (Parse.parseSnapshot text), errOf (Fe.Sonatina.Parse.parseSnapshot text))
#guard snapErr (fn "a") == (none, none)
#guard snapErr (fn "a" ++ "\n" ++ fn "b") == (none, none)
#guard ["target = \"evm-ethereum-osaka\"", "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0",
  "evm_fixed_memory_limit = 0x0", "type @s = {i256};", "type @e = enum {\n#a,\n};", g1,
  "declare external %f(i256) -> i256;", "object @o {\n}", "x"].all fun e =>
    [e ++ "\n" ++ fn "a", fn "a" ++ "\n" ++ e].all fun text =>
      hasSub (snapErr text).1 "declares functions only" &&
        hasSub (snapErr text).2 "declares functions only"

/-! ## Numbers

A value id, a block id, an array length, a fixed memory limit, a spill slot's immediate and a
global's leaf are decimal as the writer prints them (`Fe.Sonatina.Parse.decimal?`): ASCII digits,
and no leading zero.  `String.toNat?` reads `_` as a separator and leading zeros, so `v1_0` read as
`v10` and `[i64; 2_0]` as an array of 20; the corpus (v14: 1.8 million value ids, 0.5 million
block ids, 5,772 array lengths in `feproofs`, the spill slots' immediates) has no number with an `_`
or a leading zero.  Each kind has its mutants, rejected by both readers with the error of the
kind, and its twin, which reads. -/

#guard ["0", "7", "10", "123456789012345678901234567890"].all fun s =>
  (Fe.Sonatina.Parse.decimal? s).isSome
#guard Fe.Sonatina.Parse.decimal? "10" == some 10
#guard Fe.Sonatina.Parse.decimal? "0" == some 0
#guard Fe.Sonatina.Parse.decimal? "123456789012345678901234567890" == some 123456789012345678901234567890
#guard ["", "00", "01", "1_0", "_1", "1_", "+1", "-1", "1 ", " 1", "0x1", "1e3", "٣", "1٣"].all fun s =>
  (Fe.Sonatina.Parse.decimal? s).isNone
#guard Fe.Sonatina.Parse.signedDecimal? "-128" == some (-128)
#guard Fe.Sonatina.Parse.signedDecimal? "5" == some 5
#guard Fe.Sonatina.Parse.signedDecimal? "0" == some 0
#guard ["-0", "--1", "-", "+1", "-01", "-1_0", "1_0", "", "0x1"].all fun s =>
  (Fe.Sonatina.Parse.signedDecimal? s).isNone

/-- A function whose parameter, one statement's result and one operand are the value `id`. -/
def valIds (id : String) : List String :=
  [s!"func private %f({id}.i256) \{\n    block0:\n        evm_stop;\n}\n",
   stmtText s!"{id}.i256 = add 1.i256 2.i256;", stmtText s!"v1.i256 = add {id} 1.i256;",
   stmtText s!"v1.i256 = phi ({id} block0);"]
-- Value ids: `v10` and `v0` read in each place; `v1_0`, `v01`, `v00` and `v` do not.
#guard ["v10", "v0", "v7"].all fun id => (valIds id).all fun t => readsBoth (modText [tgt] [t])
#guard ["v1_0", "v01", "v00", "v_1", "v1_", "v+1", "v-1", "v٣", "v"].all fun id =>
  (valIds id).all fun t =>
    rejectsBoth (modText [tgt] [t]) "expected a value declaration" ||
      rejectsBoth (modText [tgt] [t]) "expected an operand"
#guard rejectsBoth (modText [tgt] [stmtText "v1.i256 = add v1_0 1.i256;"]) "expected an operand"
#guard rejectsBoth (modText [tgt] [stmtText "v1_0.i256 = add 1.i256 1.i256;"])
  "expected a value declaration"
#guard rejectsBoth (modText [tgt] [valIds "v01" |>.head!]) "expected a value declaration"

/-- Modules with the block `id` as a label, a jump's target, a branch's targets and a phi's source. -/
def blockIds (id : String) : List String :=
  [modText [tgt] [s!"func private %f() \{\n    block0:\n        evm_stop;\n    {id}:\n        evm_stop;\n}\n"],
   jumpText s!"jump {id};", jumpText s!"br v1 {id} block1;", jumpText s!"br v1 block1 {id};",
   modText [tgt] [stmtText s!"v1.i256 = phi (0.i256 {id});"]]
-- Block ids: `block10`, `block7` and `block1` read, `block1_0`, `block01`, `block00` and `block` do not.
#guard ["block10", "block7", "block1"].all fun id => (blockIds id).all readsBoth
#guard ["block1_0", "block01", "block00", "block_1", "block+1", "block-1", "block٣", "block"].all fun id =>
  (blockIds id).all fun t => rejectsBoth t "expected a block"

/-- A type `ty` of an array in each place a type is read: a parameter, a struct field, a global's
    type and an `alloca`. -/
def arrayTys (ty : String) : List String :=
  [s!"func private %f(v0.*{ty}) \{\n    block0:\n        evm_stop;\n}\n",
   s!"type @s = \{{ty}};\n{fn "a"}", s!"global private const {ty} $g = [];\n{fn "a"}",
   stmtText s!"v1.*{ty} = alloca {ty};"]
-- Array lengths: `[i64; 20]` and `[i64; 0]` read (a global of type `[i64; 0]` has an empty
-- initializer), `[i64; 2_0]`, `[i64; 02]`, `[i64; +2]`, `[i64; -2]`, `[i64; 0x2]` and `[i64; ]` do not.
#guard ["[i64; 0]", "[i64; 20]", "[[i64; 2]; 3]"].all fun ty =>
  (arrayTys ty).all fun t => !hasSub (errOf (Parse.parseModule (modText [tgt] [t]))) "bad array type"
#guard readsBoth (modText [tgt] [(arrayTys "[i64; 0]")[0]!])
#guard readsBoth (modText [tgt] [(arrayTys "[i64; 0]")[1]!])
#guard readsBoth (modText [tgt] [(arrayTys "[i64; 0]")[2]!])
#guard ["[i64; 2_0]", "[i64; 02]", "[i64; 00]", "[i64; +2]", "[i64; -2]", "[i64; 0x2]", "[i64; ]",
  "[[i64; 2_0]; 3]", "[[i64; 2]; 3_0]"].all fun ty =>
    (arrayTys ty).all fun t => rejectsBoth (modText [tgt] [t]) "bad array type"

/-- Both readers reject the text. -/
def rejectsAny (text : String) : Bool :=
  (errOf (Parse.parseModule text)).isSome && (errOf (Fe.Sonatina.Parse.parseModule text)).isSome

/-- `arrayTys` without the global, whose empty initializer is of an array of length 0 only. -/
def arrayTysN (ty : String) : List String := (arrayTys ty).take 2 ++ (arrayTys ty).drop 3

/-! ### Array types in the writer's form

An array type is `[T; n]` as the writer prints it: one space after the `;` and none around the
parts.  `parseTy` trimmed them, so `[i64;2]` and `[ i64 ; 2 ]` read as `[i64; 2]`; the corpus (v14:
14,925 array types in the sidecars' texts, nested ones included) has only the writer's form.  Each
mutant differs from its twin by a space (or a tab), and the twin reads in the same places. -/

#guard ["[i64; 2]", "[[i64; 2]; 3]", "[[[i8; 4]; 2]; 3]"].all fun ty =>
  (arrayTysN ty).all fun t => readsBoth (modText [tgt] [t])
#guard ["[i64; 0]", "[[i64; 0]; 0]", "[[i64; 2]; 0]"].all fun ty =>
  (arrayTys ty).all fun t => readsBoth (modText [tgt] [t])
#guard (Fe.Sonatina.Parse.parseTy "[[i64; 2]; 3]").toOption ==
  some (Ty.array (Ty.array (Ty.int 64) 2) 3)
#guard ["[i64;2]", "[ i64; 2]", "[i64 ; 2]", "[i64;  2]", "[i64; 2 ]", "[ i64 ; 2 ]", "[i64;\t2]",
  "[i64; \t2]", "[i64;2 ]", "[i64 ;2]", "[i64 ;  2 ]",
  "[[i64;2]; 3]", "[[i64; 2];3]", "[[ i64; 2]; 3]", "[[i64 ; 2]; 3]", "[[i64; 2 ]; 3]",
  "[[i64; 2] ; 3]", "[ [i64; 2]; 3]", "[[i64; 2];  3]", "[[i64; 2]; 3 ]", "[[[i8; 4]; 2];3]",
  "[[[i8;4]; 2]; 3]"].all fun ty =>
    (arrayTysN ty).all fun t => rejectsAny (modText [tgt] [t])
#guard ["[i64;0]", "[ i64; 0]", "[i64; 0 ]", "[[i64; 0];0]", "[[i64;0]; 0]"].all fun ty =>
  rejectsAny (modText [tgt] [(arrayTys ty)[2]!])
#guard errOf (Fe.Sonatina.Parse.parseTy "[i64;2]") == some "bad array type [i64;2]"
#guard errOf (Fe.Sonatina.Parse.parseTy "[i64;  2]") == some "bad array type [i64;  2]"
#guard errOf (Fe.Sonatina.Parse.parseTy "[i64; 2 ]") == some "bad array type [i64; 2 ]"
#guard errOf (Fe.Sonatina.Parse.parseTy "[ i64; 2]") == some "unsupported type  i64"
#guard errOf (Fe.Sonatina.Parse.parseTy "[i64 ; 2]") == some "unknown type i64 "
#guard errOf (Fe.Sonatina.Parse.parseTy "[[i64; 2] ; 3]") == some "bad array type [i64; 2] "
#guard errOf (Fe.Sonatina.Parse.parseTy "[ [i64; 2]; 3]") == some "unsupported type  [i64; 2]"

-- The fixed memory limit: `0`, `7` and `4096` read; `00`, `007` and `0_0` do not (`0x…` is Sonatina's
-- hexadecimal, read as before).
#guard ["0", "7", "4096", "0x00", "0x1000"].all fun l =>
  (limitOf (withHeader [tgt, s!"evm_fixed_memory_limit = {l}"])).isSome
#guard ["00", "007", "0_0", "1_000", "+7", "٣"].all fun l =>
  limitOf (withHeader [tgt, s!"evm_fixed_memory_limit = {l}"]) == none &&
    !machineReads (withHeader [tgt, s!"evm_fixed_memory_limit = {l}"])

/-- The spill-slot immediate (`entry_stack` of a block hint) is a JSON string of a decimal number. -/
def slotOf (imm : String) : Option Fe.Sonatina.Slot :=
  (Lean.Json.parse s!"\{\"imm\": \"{imm}\"}").toOption.bind fun j =>
    (Fe.Sonatina.Parse.parseSlot j).toOption
#guard slotOf "10" == some (.imm 10)
#guard slotOf "0" == some (.imm 0)
#guard slotOf (toString (2 ^ 255)) == some (.imm (2 ^ 255))
#guard ["1_0", "010", "00", "", "+1", "-1", "0x1", "1e3", "٣"].all fun s => (slotOf s).isNone

/-! ## Globals are read in full

`global private const T $g = init;` is read with its type and its initializer, which is of the
type (`GInit.fits`): an integer leaf of an integer type in the signed range of its width (`i1`:
`0` or `1`), an array of exactly its length, a struct with the fields of its declaration.  The
initializer is as `ModuleWriter` prints it: `[a, b]` or `{a, b}` with `, `, no trailing comma, no
other spaces, leaves in signed decimal.  H's reader keeps the global (`HModule.globals`); the
machine IR's reads it as strictly and drops it.  In a section's text, the type of a global names
a struct the text declares that holds no enum, and an enum variant's payload a struct or an
enum it declares. -/

/-- The globals H's reader keeps from the text of a module. -/
def globalsOf (text : String) : Option (List HGlobal) :=
  (Parse.parseModule text).toOption.map (·.globals)

#guard globalsOf (modText [tgt, g1] [fn "a"]) ==
  some [⟨"$g", .array (.int 64) 2, .array [.int 1, .int 2]⟩]
#guard globalsOf (modText [tgt, g1, g2] [fn "a"]) ==
  some [⟨"$g", .array (.int 64) 2, .array [.int 1, .int 2]⟩,
        ⟨"$h", .array (.array (.int 256) 2) 2, .array [.array [.int 2, .int 0], .array [.int 0, .int 0]]⟩]
#guard globalsOf (modText ([tgt] ++ gTypes ++ [g3, g4]) [fn "a"]) ==
  some [⟨"$k", .struct "s", .struct [.struct [.int 1], .array [.int 2, .int 3], .int (-4), .struct []]⟩,
        ⟨"$m", .array (.struct "t") 2,
          .array [.struct [.int 1, .struct [.int 2]], .struct [.int 3, .struct [.int 4]]]⟩]
#guard globalsOf (modText [tgt] [fn "a"]) == some []
-- Empty arrays and structs; and an array of length 0 is read as its length says.
#guard globalsOf (modText [tgt, "global private const [i8; 0] $e = [];"] [fn "a"]) ==
  some [⟨"$e", .array (.int 8) 0, .array []⟩]
#guard readsBoth (modText [tgt, "type @z = {};", "global private const @z $e = {};"] [fn "a"])
-- Each width's range ends, in an array of two; one past each end, and `i1`'s `2` and `-1`, are not.
def gLeaf (bits : Nat) (a b : String) : String :=
  s!"global private const [i{bits}; 2] $g = [{a}, {b}];"
#guard [1, 8, 16, 32, 64, 128, 256].all fun b =>
  readsBoth (modText [tgt, gLeaf b (if b == 1 then "0" else s!"-{2 ^ (b - 1)}")
    (if b == 1 then "1" else s!"{2 ^ (b - 1) - 1}")] [fn "a"])
#guard [8, 16, 32, 64, 128, 256].all fun b =>
  rejectsBoth (modText [tgt, gLeaf b s!"{2 ^ (b - 1)}" "0"] [fn "a"]) "not of its type" &&
  rejectsBoth (modText [tgt, gLeaf b "0" s!"-{2 ^ (b - 1) + 1}"] [fn "a"]) "not of its type" &&
  rejectsBoth (modText [tgt, gLeaf b "0" s!"{2 ^ b - 1}"] [fn "a"]) "not of its type"
#guard rejectsBoth (modText [tgt, gLeaf 1 "0" "2"] [fn "a"]) "not of its type"
#guard rejectsBoth (modText [tgt, gLeaf 1 "-1" "0"] [fn "a"]) "not of its type"
-- A shape that is not the type's: an array of another length, a struct of another field count, a
-- leaf for an array, an array for a leaf, an array for a struct, a struct for an array, a leaf of
-- a type that is not an integer, a struct that is not declared.
#guard rejectsAll (fun l => modText ([tgt] ++ gTypes ++ [l]) [fn "a"])
  [("global private const [i64; 3] $g = [1, 2];", "not of its type"),
   ("global private const [i64; 1] $g = [1, 2];", "not of its type"),
   ("global private const [i64; 0] $g = [1];", "not of its type"),
   ("global private const [i64; 2] $g = [];", "not of its type"),
   ("global private const @a $g = {};", "not of its type"),
   ("global private const @a $g = {1, 2};", "not of its type"),
   ("global private const @a $g = {{1}};", "not of its type"),
   ("global private const @a $g = [1];", "not of its type"),
   ("global private const @a $g = 1;", "not of its type"),
   ("global private const [i64; 2] $g = {1, 2};", "not of its type"),
   ("global private const [i64; 2] $g = 5;", "not of its type"),
   ("global private const i64 $g = [5];", "not of its type"),
   ("global private const [[i64; 2]; 2] $g = [[1, 2], [3]];", "not of its type"),
   ("global private const [[i64; 2]; 2] $g = [1, 2];", "not of its type"),
   ("global private const [i64; 2] $g = [[1], 2];", "not of its type"),
   ("global private const @s $g = {{1}, [2], -4, {}};", "not of its type"),
   ("global private const @s $g = {{1}, [2, 3], {-4}, {}};", "not of its type"),
   ("global private const *i64 $g = 5;", "not of its type"),
   ("global private const unit $g = 5;", "not of its type"),
   ("global private const objref<@a> $g = 5;", "not of its type"),
   ("global private const @Ghost $g = {1};", "not of its type"),
   ("global private const [@Ghost; 1] $g = [{1}];", "not of its type"),
   ("global private const @e $g = {1};", "not of its type")]
-- Not as the writer prints it.
#guard rejectsAll (fun l => modText [tgt, l] [fn "a"])
  [("global private const [i64; 2] $g = [1, 2, ];", "unsupported global"),
   ("global private const [i64; 2] $g = [1,2];", "unsupported global"),
   ("global private const [i64; 2] $g = [1 , 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [1,  2];", "unsupported global"),
   ("global private const [i64; 2] $g = [ 1, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [1, 2 ];", "unsupported global"),
   ("global private const [i64; 2] $g = [1, 2] ;", "unsupported global"),
   ("global private const [i64; 2] $g =  [1, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [1, 2]];", "unsupported global"),
   ("global private const [i64; 2] $g = [[1, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [1, , 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [,];", "unsupported global"),
   ("global private const [i64; 2] $g = [1, 2", "unsupported global"),
   ("global private const [i64; 2] $g = [01, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [1, 00];", "unsupported global"),
   ("global private const [i64; 2] $g = [1_0, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [0x1, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [-0, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [+1, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [--1, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [-, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [1.i64, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [1e3, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [٣, 2];", "unsupported global"),
   ("global private const [i64; 2] $g = [true, 2];", "unsupported global")]
#guard readsBoth (modText [tgt, "global private const [i64; 3] $g = [1, -2, 0];"] [fn "a"])

-- In a section's text the type of a global is a struct the text declares that holds no enum; and a
-- payload names a declared struct or enum, in any position.  (An empty array has no leaf to
-- reject its element type.)
def secG (decls : List String) : String := modText ([tgt] ++ decls) [fn "a"]
#guard readsSection (secG ["type @a = {i64};", "global private const @a $g = {1};"])
#guard readsSection (secG ["type @a = {i64};", "global private const [@a; 0] $g = [];"])
#guard readsSection (secG ["type @a = {i64};", "global private const [[@a; 0]; 2] $g = [[], []];"])
#guard rejectsSection (secG ["global private const [@Ghost; 0] $g = [];"])
  "the type of a global names @Ghost, which is not a struct of the text"
#guard rejectsSection (secG ["type @a = {i64};", "global private const [[@Ghost; 0]; 1] $g = [[]];"])
  "which is not a struct of the text"
#guard rejectsSection (secG ["global private const @Ghost $g = {1};"]) "not of its type"
#guard rejectsSection (secG ["type @e = enum {", "#a,", "};", "global private const [@e; 0] $g = [];"])
  "which holds an enum"
#guard rejectsSection
  (secG ["type @e = enum {", "#a,", "};", "type @h = {@e};", "global private const [@h; 0] $g = [];"])
  "which holds an enum"
#guard rejectsSection
  (secG ["type @e = enum {", "#a,", "};", "type @h = {[@e; 2]};", "type @k = {@h};",
    "global private const [@k; 0] $g = [];"]) "which holds an enum"
#guard readsSection
  (secG ["type @e = enum {", "#a,", "};", "type @h = {i64};", "global private const [@h; 0] $g = [];"])
def payload (decls : List String) (ty : String) : String :=
  secG (decls ++ ["type @e = enum {", s!"#a({ty}),", "};"])
#guard readsSection (payload [] "i256")
#guard readsSection (payload ["type @s = {i64};"] "@s")
#guard readsSection (payload ["type @s = {i64};"] "*@s")
#guard readsSection (payload ["type @s = {i64};"] "[@s; 2]")
#guard readsSection (payload ["type @s = {i64};"] "objref<@s>")
#guard readsSection (payload [] "@e")
#guard readsSection (payload ["type @f = enum {", "#b,", "};"] "@f")
#guard ["@Ghost", "*@Ghost", "[@Ghost; 2]", "objref<@Ghost>", "constref<@Ghost>", "[[*@Ghost; 2]; 3]"].all fun ty =>
  rejectsSection (payload ["type @s = {i64};"] ty) "an enum variant's payload names @Ghost, which the text does not declare"
#guard rejectsSection (secG ["type @e = enum {", "#a(@e2),", "#b(@e),", "};"])
  "an enum variant's payload names @e2, which the text does not declare"
-- The machine IR's and H's readers read a payload of an undeclared name outside a section's text
-- (a snapshot of one function has no enum, and `ir` is read apart).
#guard readsBoth (secG ["type @e = enum {", "#a(@Ghost),", "};"])

/-! ## `encodeGlobal`: the bytes of Sonatina's data section -/

/-- The bytes of a global as a list. -/
def encodes (structs : List (String × List Ty)) (ty : Ty) (init : GInit) : Option (List UInt8) :=
  (encodeGlobal structs ty init).map (·.data.toList)

-- Integers: big-endian two's complement at the type's width.
#guard encodes [] (.int 32) (.int 0x01020304) == some [1, 2, 3, 4]
#guard encodes [] (.int 16) (.int (-2)) == some [0xff, 0xfe]
#guard encodes [] (.int 8) (.int 127) == some [0x7f]
#guard encodes [] (.int 8) (.int (-128)) == some [0x80]
#guard encodes [] (.int 8) (.int 0) == some [0]
#guard encodes [] (.int 64) (.int 0x0102030405060708) == some [1, 2, 3, 4, 5, 6, 7, 8]
#guard encodes [] (.int 64) (.int (-1)) == some (List.replicate 8 0xff)
#guard encodes [] (.int 128) (.int 1) == some (List.replicate 15 0 ++ [1])
#guard encodes [] (.int 128) (.int (-2)) == some (List.replicate 15 0xff ++ [0xfe])
#guard encodes [] (.int 256) (.int 5) == some (List.replicate 31 0 ++ [5])
#guard encodes [] (.int 256) (.int (-1)) == some (List.replicate 32 0xff)
#guard encodes [] (.int 256) (.int (-(2 ^ 255))) == some (0x80 :: List.replicate 31 0)
#guard encodes [] (.int 256) (.int (2 ^ 255 - 1)) == some (0x7f :: List.replicate 31 0xff)
-- Arrays and structs: the elements and fields one after the other, no padding.
#guard encodes [] (.array (.int 8) 4) (.array [.int 1, .int 2, .int 3, .int 4]) == some [1, 2, 3, 4]
#guard encodes [] (.array (.int 16) 2) (.array [.int 258, .int (-2)]) == some [1, 2, 0xff, 0xfe]
#guard encodes [] (.array (.array (.int 8) 2) 2) (.array [.array [.int 1, .int 2], .array [.int 3, .int 4]]) ==
  some [1, 2, 3, 4]
#guard encodes [("s", [.int 8, .int 16])] (.struct "s") (.struct [.int 0x11, .int 0x2233]) ==
  some [0x11, 0x22, 0x33]
#guard encodes [("s", [.int 8, .int 16]), ("t", [.struct "s", .array (.int 8) 2])] (.array (.struct "t") 2)
    (.array [.struct [.struct [.int 1, .int 0x0203], .array [.int 4, .int 5]],
             .struct [.struct [.int 6, .int 0x0708], .array [.int 9, .int 10]]]) ==
  some [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
#guard encodes [] (.array (.int 8) 0) (.array []) == some []
#guard encodes [("z", [])] (.struct "z") (.struct []) == some []
-- An empty array's element type has an encoding too (Sonatina's `encoded_size` recurses into it
-- whatever the length), with its twins: `[i8; 0]` and the like encode to nothing.
#guard encodes [] (.array (.int 256) 0) (.array []) == some []
#guard encodes [] (.array (.array (.int 8) 0) 3) (.array [.array [], .array [], .array []]) == some []
#guard encodes [] (.array (.array (.int 8) 2) 0) (.array []) == some []
#guard encodes [("s", [.int 8])] (.array (.struct "s") 0) (.array []) == some []
#guard encodes [("z", [])] (.array (.struct "z") 0) (.array []) == some []
#guard encodes [("s", [.int 8, .array (.int 16) 0])] (.struct "s") (.struct [.int 1, .array []]) ==
  some [1]
#guard encodes [("a", [.struct "b"]), ("b", [.array (.struct "c") 0]), ("c", [.int 8])]
    (.array (.struct "a") 0) (.array []) == some []
#guard encodes [("a", [.struct "b"]), ("b", [.int 8])] (.array (.struct "a") 0) (.array []) == some []
-- The reader's text through the encoder.
#guard (do
  let m ← (Parse.parseModule (modText [tgt, "global private const [i16; 3] $g = [-2, 258, 0];"] [fn "a"])).toOption
  let g ← m.globals.head?
  encodes m.structs g.ty g.init) == some [0xff, 0xfe, 1, 2, 0, 0]
-- An empty array of an element type with no encoding has none: a pointer, `unit`, a reference, `i1`,
-- an integer of no width of the encoder, a struct that is not declared (an enum is one), or one with
-- a field that has no encoding; also nested, and as a field.
#guard encodes [] (.array (.ptr (.int 8)) 0) (.array []) == none
#guard encodes [] (.array .unit 0) (.array []) == none
#guard encodes [] (.array (.objRef (.int 256)) 0) (.array []) == none
#guard encodes [] (.array (.constRef (.int 256)) 0) (.array []) == none
#guard encodes [] (.array (.int 1) 0) (.array []) == none
#guard encodes [] (.array (.int 7) 0) (.array []) == none
#guard encodes [] (.array (.struct "ghost") 0) (.array []) == none
#guard encodes [] (.array (.struct "e") 0) (.array []) == none
#guard encodes [("h", [.int 8, .struct "e"])] (.array (.struct "h") 0) (.array []) == none
#guard encodes [("h", [.ptr (.int 8)])] (.array (.struct "h") 0) (.array []) == none
#guard encodes [("a", [.struct "b"]), ("b", [.array .unit 0])] (.array (.struct "a") 0) (.array []) == none
#guard encodes [("a", [.array (.struct "b") 2]), ("b", [.ptr (.int 8)])] (.array (.struct "a") 0)
    (.array []) == none
#guard encodes [] (.array (.array (.ptr (.int 8)) 0) 2) (.array [.array [], .array []]) == none
#guard encodes [] (.array (.array (.ptr (.int 8)) 2) 0) (.array []) == none
#guard encodes [] (.array (.array (.array .unit 0) 0) 0) (.array []) == none
#guard encodes [("s", [.int 8, .array .unit 0])] (.struct "s") (.struct [.int 1, .array []]) == none
#guard encodes [("s", [.array (.int 1) 0])] (.struct "s") (.struct [.array []]) == none
-- A struct that holds itself has no encoding, and the check ends.
#guard encodes [("r", [.array (.struct "r") 0])] (.array (.struct "r") 0) (.array []) == none
-- The same through the reader's text: `[i8; 0]` reads and encodes to nothing, the others read and have no encoding.
#guard ["[i8; 0]", "[[i8; 3]; 0]", "[[i256; 0]; 0]"].all fun ty =>
  (do
    let m ← (Parse.parseModule (modText [tgt, s!"global private const {ty} $g = [];"] [fn "a"])).toOption
    let g ← m.globals.head?
    pure (encodes m.structs g.ty g.init)) == some (some [])
#guard ["[*i8; 0]", "[unit; 0]", "[objref<i256>; 0]", "[constref<i256>; 0]", "[i1; 0]", "[@ghost; 0]",
    "[[unit; 0]; 0]", "[[unit; 3]; 0]", "[[*i8; 0]; 0]"].all fun ty =>
  (do
    let m ← (Parse.parseModule (modText [tgt, s!"global private const {ty} $g = [];"] [fn "a"])).toOption
    let g ← m.globals.head?
    pure (encodes m.structs g.ty g.init)) == some none
#guard (do
    let m ← (Parse.parseModule (modText [tgt, "type @s = {i8, [unit; 0]};",
      "global private const @s $g = {1, []};"] [fn "a"])).toOption
    let g ← m.globals.head?
    pure (encodes m.structs g.ty g.init)) == some none
-- No encoding: an `i1` leaf (Sonatina writes `true` as `0xFF`, which no test of it pins), a pointer, an
-- enum, a reference, `unit`, a struct that is not declared.
#guard encodes [] (.int 1) (.int 0) == none
#guard encodes [] (.int 1) (.int 1) == none
#guard encodes [] (.array (.int 1) 2) (.array [.int 0, .int 1]) == none
#guard encodes [("s", [.int 8, .int 1])] (.struct "s") (.struct [.int 1, .int 1]) == none
#guard encodes [] (.ptr (.int 8)) (.int 0) == none
#guard encodes [] (.array (.ptr (.int 8)) 1) (.array [.int 0]) == none
#guard encodes [] .unit (.struct []) == none
#guard encodes [] (.objRef (.int 8)) (.int 0) == none
#guard encodes [] (.constRef (.int 8)) (.int 0) == none
#guard encodes [] (.struct "e") (.struct []) == none
#guard encodes [] (.struct "ghost") (.int 0) == none
#guard encodes [] (.int 7) (.int 0) == none
-- An initializer that is not of the type: a length, a field count, a leaf where an aggregate is,
-- an aggregate where a leaf is, a leaf out of range.
#guard encodes [] (.array (.int 8) 2) (.array [.int 1]) == none
#guard encodes [] (.array (.int 8) 2) (.array [.int 1, .int 2, .int 3]) == none
#guard encodes [] (.array (.int 8) 0) (.array [.int 1]) == none
#guard encodes [("s", [.int 8])] (.struct "s") (.struct []) == none
#guard encodes [("s", [.int 8])] (.struct "s") (.struct [.int 1, .int 2]) == none
#guard encodes [] (.array (.int 8) 2) (.int 1) == none
#guard encodes [] (.array (.int 8) 2) (.struct [.int 1, .int 2]) == none
#guard encodes [("s", [.int 8])] (.struct "s") (.array [.int 1]) == none
#guard encodes [] (.int 8) (.array [.int 1]) == none
#guard encodes [] (.int 8) (.int 128) == none
#guard encodes [] (.int 8) (.int (-129)) == none
#guard encodes [] (.int 256) (.int (2 ^ 255)) == none

/-! ## Aggregates: reading

`agg.make T a₀ …` (an operand or `zero.T` of a struct or array type for each field) and
`extract_value v k` with an immediate index are H's own instructions (`HInst.aggMake`,
`HInst.extractConst`); an `extract_value` with a value index and `insert_value` stay the machine
IR's, and `zero.` is read nowhere but as a field of `agg.make`.  The machine IR's reader reads none
of the first two. -/

/-- A module with a few struct types and one function that runs `body` (and stops). -/
def aggMod (body : String) : String :=
  modText [tgt, "type @p = {i256, i256};", "type @e = {};", "type @q = {@p, i256};",
    "type @pp = {*i256, i256};", "type @zp = {@pp, i256};", "type @n = {i8, i256};",
    "type @a3 = {[i256; 3], i256};", "type @ez = {[unit; 0], i256};", "type @ze = {[@e; 0], i256};"]
    [prog body]

/-- The statements of the module's first function, if the H reader reads it. -/
def aggStmts (body : String) : Option (List HStmt) :=
  match Parse.parseModule (aggMod body) with
  | .ok m => m.funcs.head?.map fun f => f.blocks.flatMap (·.body)
  | .error _ => none

/-- The error the H reader gives, `none` if it reads. -/
def aggErr (body : String) : Option String := errOf (Parse.parseModule (aggMod body))

private def sp : Ty := .struct "p"
private def sq : Ty := .struct "q"
private def se : Ty := .struct "e"

-- A struct of two operands; a nested struct whose first field is a value; an array.
#guard aggStmts "        v1.@p = agg.make @p 1.i256 2.i256;\n        evm_stop;\n" ==
  some [⟨[(1, sp)], .aggMake sp [.op (k 1), .op (k 2)]⟩]
#guard aggStmts "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.@q = agg.make @q v1 3.i256;\n        evm_stop;\n" ==
  some [⟨[(1, sp)], .aggMake sp [.op (k 1), .op (k 2)]⟩,
    ⟨[(2, sq)], .aggMake sq [.op (v 1), .op (k 3)]⟩]
#guard aggStmts "        v1.[i256; 2] = agg.make [i256; 2] 1.i256 2.i256;\n        evm_stop;\n" ==
  some [⟨[(1, .array i256 2)], .aggMake (.array i256 2) [.op (k 1), .op (k 2)]⟩]
#guard aggStmts "        v1.[[i256; 2]; 1] = agg.make [[i256; 2]; 1] zero.[i256; 2];\n        evm_stop;\n" ==
  some [⟨[(1, .array (.array i256 2) 1)], .aggMake (.array (.array i256 2) 1) [.zero (.array i256 2)]⟩]
-- A type without fields takes no operand.
#guard aggStmts "        v1.@e = agg.make @e;\n        evm_stop;\n" == some [⟨[(1, se)], .aggMake se []⟩]
-- `zero.T` fields, as the writer prints a zero aggregate.
#guard aggStmts "        v1.@q = agg.make @q zero.@p 3.i256;\n        evm_stop;\n" ==
  some [⟨[(1, sq)], .aggMake sq [.zero sp, .op (k 3)]⟩]
#guard aggStmts "        v1.@q = agg.make @q zero.@p 3.i256;\n        v2.@p = extract_value v1 0.i256;\n        evm_stop;\n" ==
  some [⟨[(1, sq)], .aggMake sq [.zero sp, .op (k 3)]⟩, ⟨[(2, sp)], .extractConst (v 1) 0⟩]
-- `extract_value` with an immediate index, of a scalar or an aggregate; with a value index it is
-- the machine IR's (and stuck).
#guard aggStmts "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.i256 = extract_value v1 1.i256;\n        evm_stop;\n" ==
  some [⟨[(1, sp)], .aggMake sp [.op (k 1), .op (k 2)]⟩, ⟨[(2, i256)], .extractConst (v 1) 1⟩]
#guard aggStmts "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.i256 = extract_value v1 v1;\n        evm_stop;\n" ==
  some [⟨[(1, sp)], .aggMake sp [.op (k 1), .op (k 2)]⟩,
    ⟨[(2, i256)], .base (.extractValue (v 1) (v 1))⟩]
-- A field count or a type that does not fit is read (and stuck, below).
#guard aggStmts "        v1.@p = agg.make @p 1.i256;\n        evm_stop;\n" ==
  some [⟨[(1, sp)], .aggMake sp [.op (k 1)]⟩]
#guard aggStmts "        v1.i256 = agg.make i256 1.i256;\n        evm_stop;\n" ==
  some [⟨[(1, i256)], .aggMake i256 [.op (k 1)]⟩]
-- Aggregate `mload`, `mstore` and `phi` are read as the scalar ones are.
#guard aggStmts "        v1.*@p = alloca @p;\n        v2.@p = mload v1 @p;\n        mstore v1 v2 @p;\n        evm_stop;\n" ==
  some [⟨[(1, .ptr sp)], .base (.alloca sp)⟩, ⟨[(2, sp)], .base (.mload (v 1) sp)⟩,
    ⟨[], .base (.mstore (v 1) (v 2) sp)⟩]
#guard (aggErr "        v1.*@p = alloca @p;\n        v2.@p = mload v1 @p;\n        jump block1;\n    block1:\n        v3.@p = phi (v2 block0);\n        evm_stop;\n").isNone
-- The machine IR's reader knows none of the new instructions.
#guard errOf (Fe.Sonatina.Parse.parseModule (aggMod "        v1.@p = agg.make @p 1.i256 2.i256;\n        evm_stop;\n")) |>.isSome
#guard errOf (Fe.Sonatina.Parse.parseModule (aggMod "        v2.i256 = extract_value v1 1.i256;\n        evm_stop;\n")) |>.isNone
-- `zero.` is read as a field of `agg.make` and nowhere else; the type is a struct or an array.
#guard hasSub (aggErr "        v1.@q = agg.make @q zero.i256 3.i256;\n        evm_stop;\n")
  "zero. of a type that is not a struct or an array"
#guard hasSub (aggErr "        v1.@q = agg.make @q zero.unit 3.i256;\n        evm_stop;\n")
  "zero. of a type that is not a struct or an array"
#guard hasSub (aggErr "        v1.@q = agg.make @q zero.*i256 3.i256;\n        evm_stop;\n")
  "zero. of a type that is not a struct or an array"
#guard hasSub (aggErr "        v1.@q = agg.make @q zero.objref<i256> 3.i256;\n        evm_stop;\n")
  "zero. of a type that is not a struct or an array"
-- The semantics agree with the reader (review 78): `zero.T` at a scalar, a pointer or an object reference
-- has no value, as `zero.*T` has none; at an aggregate it has one, also when a field is a pointer or an
-- object reference.
private def zeroCtx : Ctx :=
  ⟨fun _ => none, [("pp", [.ptr (.int 256), .int 256]), ("po", [.objRef (.int 256), .int 256])], []⟩
#guard (evalAggArg zeroCtx {} (.zero (.objRef (.int 256)))).isNone
#guard (evalAggArg zeroCtx {} (.zero (.ptr (.int 256)))).isNone
#guard (evalAggArg zeroCtx {} (.zero (.int 256))).isNone
#guard (evalAggArg zeroCtx {} (.zero (.struct "po"))).isSome
#guard (evalAggArg zeroCtx {} (.zero (.struct "pp"))).isSome
#guard (evalAggArg zeroCtx {} (.zero (.array (.objRef (.int 256)) 2))).isSome
-- (`zero.@p` for the one field of two is a count the reader does not check.)
#guard (aggErr "        v1.@q = agg.make @q zero.@p;\n        evm_stop;\n").isNone
#guard hasSub (aggErr "        v1.i256 = add zero.i256 1.i256;\n        evm_stop;\n") "expected an operand"
#guard hasSub (aggErr "        v1.@p = add zero.@p 1.i256;\n        evm_stop;\n") "expected an operand"
#guard hasSub (aggErr "        mstore 0.i256 zero.@p @p;\n        evm_stop;\n") "expected an operand"
#guard hasSub (aggErr "        v1.@p = extract_value zero.@q 0.i256;\n        evm_stop;\n") "expected an operand"
#guard hasSub (aggErr "        v2.@p = phi (zero.@p block0);\n        evm_stop;\n") "expected an operand"
#guard (aggErr "        v1.@p = zero.@p;\n        evm_stop;\n").isSome
-- Operands, types and counts of `agg.make` and `extract_value` as the writer prints them.
#guard (aggErr "        v1.@p = agg.make 1.i256 2.i256;\n        evm_stop;\n").isSome
#guard (aggErr "        v1.@p = agg.make @p 1.i257;\n        evm_stop;\n").isSome
#guard (aggErr "        v1.@p = agg.make;\n        evm_stop;\n").isSome
#guard (aggErr "        v1.i256 = extract_value 1.i256;\n        evm_stop;\n").isSome
#guard (aggErr "        v1.i256 = extract_value v2 0.i256 1.i256;\n        evm_stop;\n").isSome
-- The names a line uses are checked as for any: a struct the text does not declare.
#guard hasSub (errOf (Parse.parseSectionModule (modText [tgt] [prog "        v1.@z = agg.make @z;\n        evm_stop;\n"])))
  "a function names @z, which is not a struct of the text"
#guard (errOf (Parse.parseSectionModule (aggMod "        v1.@e = agg.make @e;\n        evm_stop;\n"))).isNone

/-! ### Running aggregates

`agg.make`, `extract_value`, an aggregate `phi`, `mload` and `mstore` on the struct and array types
of `aggMod`, each under both oracles where the result does not depend on the address words. -/

/-- The outcome of running the module `aggMod body`, entered at `%main`. -/
def aggOut (o : Oracle) (body : String) : String := outcome o (aggMod body)

-- A struct: its fields in order; a nested struct; an array.
#guard aggOut apart ("        v1.@p = agg.make @p 7.i256 9.i256;\n        v2.i256 = extract_value v1 1.i256;\n" ++ ret1 "v2") == "return [9]"
#guard aggOut same ("        v1.@p = agg.make @p 7.i256 9.i256;\n        v2.i256 = extract_value v1 0.i256;\n" ++ ret1 "v2") == "return [7]"
#guard aggOut apart ("        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.@q = agg.make @q v1 3.i256;\n        v3.@p = extract_value v2 0.i256;\n        v4.i256 = extract_value v3 1.i256;\n" ++ ret1 "v4") == "return [2]"
#guard aggOut apart ("        v1.[i256; 3] = agg.make [i256; 3] 4.i256 5.i256 6.i256;\n        v2.i256 = extract_value v1 2.i256;\n" ++ ret1 "v2") == "return [6]"
-- The empty struct has no fields and no bytes: it is stored and loaded at an integer address
-- without `ub`.
#guard aggOut apart "        v1.@e = agg.make @e;\n        v2.*@e = alloca @e;\n        mstore v2 v1 @e;\n        v3.@e = mload v2 @e;\n        evm_stop;\n" == "return []"
#guard aggOut apart "        v1.@e = agg.make @e;\n        mstore 0.i256 v1 @e;\n        v3.@e = mload 0.i256 @e;\n        evm_stop;\n" == "return []"
-- `zero.T` fields are zeros, also under a pointer leaf (an integer, so an access through it is `ub`).
#guard aggOut apart ("        v1.@q = agg.make @q zero.@p 3.i256;\n        v2.@p = extract_value v1 0.i256;\n        v3.i256 = extract_value v2 1.i256;\n" ++ ret1 "v3") == "return [0]"
#guard aggOut apart ("        v1.[i256; 2] = agg.make [i256; 2] 5.i256 6.i256;\n        v2.@q = agg.make @q zero.@p 3.i256;\n        v3.i256 = extract_value v2 1.i256;\n" ++ ret1 "v3") == "return [3]"
#guard aggOut apart "        v1.@zp = agg.make @zp zero.@pp 1.i256;\n        v2.@pp = extract_value v1 0.i256;\n        v3.*i256 = extract_value v2 0.i256;\n        v4.i256 = mload v3 i256;\n        evm_stop;\n" == "ub"
-- A scalar `extract_value` of a field, an aggregate one of a field, and a field of a loaded aggregate.
#guard aggOut apart ("        v1.*@p = alloca @p;\n        v2.@p = agg.make @p 5.i256 6.i256;\n        mstore v1 v2 @p;\n        v3.@p = mload v1 @p;\n        v4.i256 = extract_value v3 1.i256;\n" ++ ret1 "v4") == "return [6]"
-- An aggregate `phi`.
def aggPhi : String :=
  "func private %main() {\n    block0:\n        v1.@p = agg.make @p 1.i256 2.i256;\n        jump block1;\n    block1:\n        v2.@p = phi (v1 block0);\n        v3.i256 = extract_value v2 1.i256;\n" ++ ret1 "v3" ++ "}\n"
#guard outcome apart (modText [tgt, "type @p = {i256, i256};"] [aggPhi]) == "return [2]"
def aggPhi2 : String :=
  "func private %main() {\n    block0:\n        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.@p = agg.make @p 3.i256 4.i256;\n        br 1.i1 block1 block2;\n    block1:\n        jump block3;\n    block2:\n        jump block3;\n    block3:\n        v4.@p = phi (v1 block1) (v2 block2);\n        v5.i256 = extract_value v4 0.i256;\n" ++ ret1 "v5" ++ "}\n"
#guard outcome apart (modText [tgt, "type @p = {i256, i256};"] [aggPhi2]) == "return [1]"
-- The layout: a struct's fields one word each in order; a nested struct inline; an array's elements.
#guard aggOut apart ("        v1.*@p = alloca @p;\n        v2.@p = agg.make @p 5.i256 6.i256;\n        mstore v1 v2 @p;\n        v3.*i256 = gep v1 0.i256 1.i256;\n        v4.i256 = mload v3 i256;\n" ++ ret1 "v4") == "return [6]"
#guard aggOut apart ("        v1.*@q = alloca @q;\n        v2.@p = agg.make @p 1.i256 2.i256;\n        v3.@q = agg.make @q v2 3.i256;\n        mstore v1 v3 @q;\n        v4.*i256 = gep v1 0.i256 1.i256;\n        v5.i256 = mload v4 i256;\n" ++ ret1 "v5") == "return [3]"
#guard aggOut apart ("        v1.*@q = alloca @q;\n        v2.@p = agg.make @p 1.i256 2.i256;\n        v3.@q = agg.make @q v2 3.i256;\n        mstore v1 v3 @q;\n        v4.*i256 = gep v1 0.i256 0.i256 1.i256;\n        v5.i256 = mload v4 i256;\n" ++ ret1 "v5") == "return [2]"
#guard aggOut apart ("        v1.*@a3 = alloca @a3;\n        v2.[i256; 3] = agg.make [i256; 3] 7.i256 8.i256 9.i256;\n        v3.@a3 = agg.make @a3 v2 10.i256;\n        mstore v1 v3 @a3;\n        v4.*i256 = gep v1 0.i256 0.i256 2.i256;\n        v5.i256 = mload v4 i256;\n" ++ ret1 "v5") == "return [9]"
-- Leaves written one by one are read as an aggregate.
#guard aggOut apart ("        v1.*@p = alloca @p;\n        mstore v1 5.i256 i256;\n        v2.*i256 = gep v1 0.i256 1.i256;\n        mstore v2 6.i256 i256;\n        v3.@p = mload v1 @p;\n        v4.i256 = extract_value v3 1.i256;\n" ++ ret1 "v4") == "return [6]"
-- Fresh bytes load as an aggregate, leaf by leaf (R2).
#guard aggOut apart ("        v1.*@p = alloca @p;\n        v2.@p = mload v1 @p;\n        v3.i256 = extract_value v2 1.i256;\n        v4.i256 = and v3 255.i256;\n" ++ ret1 "v4") == "return [171]"
-- A pointer field keeps its origin through an aggregate store and load (E3, §3.4).
#guard aggOut apart ("        v1.*i256 = alloca i256;\n        mstore v1 9.i256 i256;\n        v2.@pp = agg.make @pp v1 4.i256;\n        v3.*@pp = alloca @pp;\n        mstore v3 v2 @pp;\n        v4.@pp = mload v3 @pp;\n        v5.*i256 = extract_value v4 0.i256;\n        v6.i256 = mload v5 i256;\n" ++ ret1 "v6") == "return [9]"
#guard aggOut same ("        v1.*i256 = alloca i256;\n        mstore v1 9.i256 i256;\n        v2.@pp = agg.make @pp v1 4.i256;\n        v3.*@pp = alloca @pp;\n        mstore v3 v2 @pp;\n        v4.@pp = mload v3 @pp;\n        v5.*i256 = extract_value v4 0.i256;\n        v6.i256 = mload v5 i256;\n" ++ ret1 "v6") == "return [9]"
-- Out of bounds, and through an integer address, an aggregate access is `ub` (U1a, U1b).
#guard aggOut apart "        v1.*i256 = alloca i256;\n        v2.@p = mload v1 @p;\n        evm_stop;\n" == "ub"
#guard aggOut apart "        v1.*i256 = alloca i256;\n        v2.@p = agg.make @p 1.i256 2.i256;\n        mstore v1 v2 @p;\n        evm_stop;\n" == "ub"
#guard aggOut apart "        v2.@p = mload 0.i256 @p;\n        evm_stop;\n" == "ub"
#guard aggOut same "        v1.*@p = alloca @p;\n        v2.*i256 = gep v1 0.i256 1.i256;\n        v3.@p = mload v2 @p;\n        evm_stop;\n" == "ub"
-- A narrow leaf with high bits set is `ub`, as the scalar load of it is (U2b).
#guard aggOut apart "        v1.*@n = alloca @n;\n        mstore v1 256.i256 i256;\n        v2.@n = mload v1 @n;\n        evm_stop;\n" == "ub"
#guard aggOut apart "        v1.*@n = alloca @n;\n        mstore v1 255.i256 i256;\n        v2.@n = mload v1 @n;\n        evm_stop;\n" == "return []"
#guard aggOut apart ("        v1.*@n = alloca @n;\n        v2.@n = agg.make @n 100.i8 77.i256;\n        mstore v1 v2 @n;\n        v3.@n = mload v1 @n;\n        v4.i256 = extract_value v3 1.i256;\n" ++ ret1 "v4") == "return [77]"
-- What stays stuck.
def isStuck (o : String) : Bool := o.startsWith "stuck"
/-- The body reads, and its run is stuck: not a reader error that leaves nothing to run. -/
def stuckAgg (body : String) : Bool := (aggErr body).isNone && isStuck (aggOut apart body)
-- `agg.make` of a field count that does not fit, of a scalar type, of operands of the wrong type, of
-- a type with a field no value has (`unit`), or of a `zero.` of the wrong type.
#guard stuckAgg "        v1.@p = agg.make @p 1.i256;\n        evm_stop;\n"
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256 3.i256;\n        evm_stop;\n"
#guard stuckAgg "        v1.i256 = agg.make i256 1.i256;\n        evm_stop;\n"
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i8;\n        evm_stop;\n"
#guard stuckAgg "        v1.@q = agg.make @q 1.i256 2.i256;\n        evm_stop;\n"
#guard stuckAgg "        v1.@q = agg.make @q zero.@e 2.i256;\n        evm_stop;\n"
#guard stuckAgg "        v1.@e = agg.make @p 1.i256 2.i256;\n        evm_stop;\n"
-- `extract_value` past the fields, of a scalar, with a value index.
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.i256 = extract_value v1 2.i256;\n        evm_stop;\n"
#guard stuckAgg "        v2.i256 = extract_value 1.i256 0.i256;\n        evm_stop;\n"
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.i256 = extract_value v1 0.i256;\n        v3.i256 = extract_value v1 v2;\n        evm_stop;\n"
-- A scalar instruction or terminator given an aggregate.
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.i256 = add v1 v1;\n        evm_stop;\n"
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.i1 = is_zero v1;\n        evm_stop;\n"
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.i256 = evm_sload v1;\n        evm_stop;\n"
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.i256 = evm_keccak256_words v1;\n        evm_stop;\n"
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.i256 = black_box v1;\n        evm_stop;\n"
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.i256 = mload v1 i256;\n        evm_stop;\n"
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256;\n        v3.*i256 = alloca i256;\n        mstore v3 v1 i256;\n        evm_stop;\n"
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256;\n        br v1 block0 block0;\n"
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256;\n        evm_return v1 1.i256;\n"
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256;\n        evm_revert 0.i256 v1;\n"
-- A function returns an aggregate (`ret` does not guard on one): the caller types the result where it
-- binds it, by `bindVals` (`Val.fitsIn` against the call statement's declared result types).
def retAgg (decl : String) : String := modText [tgt, "type @p = {i256, i256};", "type @q = {i256, i256, i256};"] [
  "func private %f() -> @p {\n    block0:\n        v1.@p = agg.make @p 1.i256 2.i256;\n        return v1;\n}\n",
  s!"func private %main() \{\n    block0:\n        {decl} = call %f;\n        evm_stop;\n}\n"]
#guard (errOf (Parse.parseModule (retAgg "v2.@p"))).isNone && outcome apart (retAgg "v2.@p") == "return []"
-- The returned fields are those the callee built.
def retAggUse : String := modText [tgt, "type @p = {i256, i256};"] [
  "func private %f() -> @p {\n    block0:\n        v1.@p = agg.make @p 1.i256 2.i256;\n        return v1;\n}\n",
  "func private %main() {\n    block0:\n        v2.@p = call %f;\n        v3.i256 = extract_value v2 1.i256;\n" ++ ret1 "v3" ++ "}\n"]
#guard outcome apart retAggUse == "return [2]"
#guard outcome same retAggUse == "return [2]"
-- A result declared at another aggregate type, at a scalar type, or with the wrong count of results is
-- stuck where the caller binds it, as an argument of the wrong type is where the callee binds it.
#guard (errOf (Parse.parseModule (retAgg "v2.@q"))).isNone && isStuck (outcome apart (retAgg "v2.@q"))
#guard (errOf (Parse.parseModule (retAgg "v2.i256"))).isNone && isStuck (outcome apart (retAgg "v2.i256"))
#guard (errOf (Parse.parseModule (retAgg "(v2.@p, v3.i256)"))).isNone &&
  isStuck (outcome apart (retAgg "(v2.@p, v3.i256)"))
-- An aggregate with a narrow leaf returns with the leaf in range, and a caller that declares the
-- same struct binds it; one that declares a struct with a wider leaf cannot (the type is the check).
def retAggNarrow (decl : String) : String :=
  modText [tgt, "type @n = {i8, i256};", "type @m = {i16, i256};"] [
  "func private %f() -> @n {\n    block0:\n        v1.@n = agg.make @n -56.i8 77.i256;\n        return v1;\n}\n",
  s!"func private %main() \{\n    block0:\n        {decl} = call %f;\n        v3.i8 = extract_value v2 0.i256;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4" ++ "}\n"]
#guard outcome apart (retAggNarrow "v2.@n") == "return [200]"
#guard isStuck (outcome apart (retAggNarrow "v2.@m"))
-- The values a `return` gives are not checked against the function's declared result types: there is
-- no rule for it, and one would only make the input of a refinement stuck where its output (an ABI
-- expansion that reads the declared types) is defined, which no refinement allows.  A function whose
-- `return` does not fit its signature is typed by its caller's declaration alone; a pass that
-- changes the signature must check statically that each `return` operand is declared at the
-- signature's types (`s3/h1/HANDOFF.md`, review 73 F2).
def retWrong (decl : String) : String :=
  modText [tgt, "type @p = {i256, i256};", "type @q = {i256, i256, i256};", "type @e = {};"] [
  "func private %f() -> @p {\n    block0:\n        v1.@q = agg.make @q 1.i256 2.i256 3.i256;\n        return v1;\n}\n",
  "func private %g() -> @e {\n    block0:\n        return 1.i256;\n}\n",
  s!"func private %main() \{\n    block0:\n        {decl}\n        evm_stop;\n}\n"]
#guard isStuck (outcome apart (retWrong "v2.@p = call %f;"))
#guard outcome apart (retWrong "v2.@q = call %f;") == "return []"
#guard isStuck (outcome apart (retWrong "v2.@e = call %g;"))
#guard outcome apart (retWrong "v2.i256 = call %g;") == "return []"
-- An aggregate and a scalar are returned together; a pointer field keeps its origin through the return
-- (the callee's block is the caller's afterwards, blocks never die).
def retAgg2 : String := modText [tgt, "type @pp = {*i256, i256};"] [
  "func private %f() -> (@pp, i256) {\n    block0:\n        v1.*i256 = alloca i256;\n        mstore v1 9.i256 i256;\n        v2.@pp = agg.make @pp v1 4.i256;\n        return v2 5.i256;\n}\n",
  "func private %main() {\n    block0:\n        (v2.@pp, v3.i256) = call %f;\n        v4.*i256 = extract_value v2 0.i256;\n        v5.i256 = mload v4 i256;\n        v6.i256 = add v5 v3;\n" ++ ret1 "v6" ++ "}\n"]
#guard outcome apart retAgg2 == "return [14]"
-- An aggregate returned through a call that discards no result, in a loop of the callee's: the value
-- is the last one.
def retAggPhi : String := modText [tgt, "type @p = {i256, i256};"] [
  "func private %f() -> @p {\n    block0:\n        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.@p = agg.make @p 3.i256 4.i256;\n        br 0.i1 block1 block2;\n    block1:\n        return v1;\n    block2:\n        return v2;\n}\n",
  "func private %main() {\n    block0:\n        v2.@p = call %f;\n        v3.i256 = extract_value v2 0.i256;\n" ++ ret1 "v3" ++ "}\n"]
#guard outcome apart retAggPhi == "return [3]"
-- A nested aggregate, an array and the empty struct are returned as the others are.
def retAggNest : String := modText [tgt, "type @p = {i256, i256};", "type @q = {@p, i256};", "type @e = {};"] [
  "func private %f() -> @q {\n    block0:\n        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.@q = agg.make @q v1 3.i256;\n        return v2;\n}\n",
  "func private %g() -> [i256; 2] {\n    block0:\n        v1.[i256; 2] = agg.make [i256; 2] 7.i256 8.i256;\n        return v1;\n}\n",
  "func private %h() -> @e {\n    block0:\n        v1.@e = agg.make @e;\n        return v1;\n}\n",
  "func private %main() {\n    block0:\n        v2.@q = call %f;\n        v3.@p = extract_value v2 0.i256;\n        v4.i256 = extract_value v3 1.i256;\n        v5.[i256; 2] = call %g;\n        v6.i256 = extract_value v5 1.i256;\n        v7.@e = call %h;\n        v8.i256 = add v4 v6;\n" ++ ret1 "v8" ++ "}\n"]
#guard outcome apart retAggNest == "return [10]"
-- `wfH` still rejects an aggregate signature and call (Slice 1 is unchanged).
#guard reasons (retAgg "v2.@p") == ["aggregateValue", "aggregateValue", "aggregate", "aggregateValue"]
-- A store of a scalar to an aggregate type, or of an aggregate of another type; a load of a type
-- that is not one of H's values.
#guard stuckAgg "        v1.*@p = alloca @p;\n        mstore v1 1.i256 @p;\n        evm_stop;\n"
#guard stuckAgg "        v1.*@p = alloca @p;\n        v2.@e = agg.make @e;\n        mstore v1 v2 @p;\n        evm_stop;\n"
#guard stuckAgg "        v1.*@p = alloca @p;\n        v2.unit = mload v1 unit;\n        evm_stop;\n"
#guard stuckAgg "        v1.*@p = alloca @p;\n        v2.@zz = mload v1 @zz;\n        evm_stop;\n"
-- `evm_malloc` of an aggregate size is stuck, as every scalar instruction is (it used to allocate
-- 0 bytes); of a word it still allocates.
#guard stuckAgg "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.*i256 = evm_malloc v1;\n        evm_stop;\n"
#guard aggOut apart "        v2.*i256 = evm_malloc 32.i256;\n        evm_stop;\n" == "return []"
-- A zero-length array is an H type exactly when its element is: `[i256; 0]` and `[@e; 0]` are, and
-- `agg.make`, `mload`, `mstore` and a `zero.` field of `[unit; 0]`, `[constref<i256>; 0]` and an
-- undeclared struct's are stuck (they used to go through, though `sizeOf` has no size for the
-- last); `[objref<i256>; 0]` is one, as `[*i256; 0]` is, an object reference being a word.
#guard aggOut apart ("        v1.[i256; 0] = agg.make [i256; 0];\n        v2.*[i256; 0] = alloca [i256; 0];\n        mstore v2 v1 [i256; 0];\n        v3.[i256; 0] = mload v2 [i256; 0];\n        evm_stop;\n") == "return []"
#guard aggOut apart ("        v1.[@e; 0] = agg.make [@e; 0];\n        v2.@ze = agg.make @ze zero.[@e; 0] 7.i256;\n        v3.i256 = extract_value v2 1.i256;\n" ++ ret1 "v3") == "return [7]"
#guard aggOut apart ("        v1.[@e; 0] = mload 0.i256 [@e; 0];\n        evm_stop;\n") == "return []"
#guard stuckAgg "        v1.[unit; 0] = agg.make [unit; 0];\n        evm_stop;\n"
#guard aggOut apart "        v1.[objref<i256>; 0] = agg.make [objref<i256>; 0];\n        evm_stop;\n" == "return []"
#guard stuckAgg "        v1.[constref<i256>; 0] = agg.make [constref<i256>; 0];\n        evm_stop;\n"
#guard stuckAgg "        v1.[@undeclared; 0] = agg.make [@undeclared; 0];\n        evm_stop;\n"
#guard stuckAgg "        v1.@ez = agg.make @ez zero.[unit; 0] 1.i256;\n        evm_stop;\n"
#guard stuckAgg "        v1.[unit; 0] = mload 0.i256 [unit; 0];\n        evm_stop;\n"
#guard stuckAgg "        v1.[@undeclared; 0] = mload 0.i256 [@undeclared; 0];\n        evm_stop;\n"
#guard stuckAgg "        v1.[@undeclared; 0] = agg.make [@e; 0];\n        v2.*[@undeclared; 0] = alloca [@e; 0];\n        mstore v2 v1 [@undeclared; 0];\n        evm_stop;\n"
-- Aggregate values are exactly equal as values: a kernel test of the hand-written `DecidableEq`.
example : H.Val.agg [.int 1 0, .agg [.ptr 2 3], .agg []] = .agg [.int 1 0, .agg [.ptr 2 3], .agg []] := by
  decide +kernel
example : H.Val.agg [.int 1 0, .agg [.ptr 2 3]] ≠ .agg [.int 1 0, .agg [.ptr 2 4]] := by decide +kernel
example : H.Val.agg [.int 1 0] ≠ .agg [.int 1 0, .agg []] := by decide +kernel
example : H.Val.agg [] ≠ .int 0 0 := by decide +kernel
-- `fitsIn` and `zeroOf` in the kernel.
example : (H.Val.agg [.int 256 1, .agg [.int 256 2, .int 256 3]]).fitsIn
    [("p", [i256, i256]), ("q", [.struct "p", i256])] (.struct "q") = false := by decide +kernel
example : (H.Val.agg [.agg [.int 256 2, .int 256 3], .int 256 1]).fitsIn
    [("p", [i256, i256]), ("q", [.struct "p", i256])] (.struct "q") = true := by decide +kernel
example : H.Val.zeroOf [("p", [i256, i256]), ("q", [.struct "p", .ptr i256])] 64 (.struct "q") =
    some (.agg [.agg [.int 256 0, .int 256 0], .int 256 0]) := by decide +kernel
-- `Ty.hType`, `sizeOf` and `Val.zeroOf` agree on zero-length arrays: all three look at the element.
example : Ty.hType [("S", [i256])] 64 (.array (.struct "S") 0) = true := by decide +kernel
example : Ty.hType [] 64 (.array i256 0) = true := by decide +kernel
example : Ty.hType [] 64 (.array (.struct "u") 0) = false := by decide +kernel
example : Ty.hType [] 64 (.array .unit 0) = false := by decide +kernel
example : Ty.hType [] 64 (.array (.objRef i256) 0) = true := by decide +kernel
example : Ty.hType [] 64 (.objRef i256) = true := by decide +kernel
example : sizeOf [] 64 (.array (.objRef i256) 0) = some 0 := by decide +kernel
example : sizeOf [] 64 (.objRef (.struct "u")) = some 32 := by decide +kernel
example : H.Val.zeroOf [] 64 (.objRef i256) = some (.int 256 0) := by decide +kernel
example : Ty.hType [] 64 (.array (.constRef i256) 0) = false := by decide +kernel
example : sizeOf [] 64 (.array (.struct "u") 0) = none := by decide +kernel
example : H.Val.zeroOf [] 64 (.array (.struct "u") 0) = none := by decide +kernel
example : H.Val.zeroOf [] 64 (.array .unit 0) = none := by decide +kernel
example : H.Val.zeroOf [("S", [i256])] 64 (.array (.struct "S") 0) = some (.agg []) := by decide +kernel

/-! ### `wfH` rejects aggregates

The values of H (Slice 1) are scalars: an aggregate parameter, phi or result, an aggregate `mload`
or `mstore` and the aggregate instructions are rejected as before the reader knew them. -/

#guard reasons (aggMod "        v1.@p = agg.make @p 1.i256 2.i256;\n        evm_stop;\n") ==
  ["aggregateValue", "aggregate"]
#guard reasons (aggMod "        v1.@e = agg.make @e;\n        evm_stop;\n") == ["aggregateValue", "aggregate"]
#guard reasons (aggMod "        v1.@p = agg.make @p zero.@p 2.i256;\n        evm_stop;\n") ==
  ["aggregateValue", "aggregate"]
#guard reasons (aggMod "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.i256 = extract_value v1 1.i256;\n        evm_stop;\n") ==
  ["aggregateValue", "aggregate", "aggregate"]
#guard reasons (aggMod "        v1.*@p = alloca @p;\n        v2.@p = mload v1 @p;\n        evm_stop;\n") ==
  ["aggregateValue", "memType"]
#guard reasons (aggMod "        v1.*@p = alloca @p;\n        mstore v1 1.i256 @p;\n        evm_stop;\n") == ["memType"]
#guard reasons (aggMod "        v1.*@p = alloca @p;\n        v2.@p = mload v1 @p;\n        jump block1;\n    block1:\n        v3.@p = phi (v2 block0);\n        evm_stop;\n") ==
  ["aggregateValue", "aggregateValue", "memType"]
#guard reasons (aggMod "        v1.i256 = extract_value 1.i256 0.i256;\n        evm_stop;\n") == ["aggregate"]

/-! ### An access does not wrap the address space

`State.range` resolves an access only if `o + len ≤ size` and `o + len < 2 ^ 256`: a block's `size` is
not bounded by any state invariant (`AddrOk` bounds what a run allocates), and `gep` adds modulo
`2 ^ 256`, so an access that passes the first test alone could reach the end of the address space.  The state has one block of
`2 ^ 256 + 64` bytes whose `bytes` array has 64 cells (`State.write` sets cells with `set!`, which
the interpreter would panic on past the end of `bytes`, so these are kernel evaluations). -/

/-- One block of `2 ^ 256 + 64` bytes. -/
def wrapSt : State :=
  let I : ExecutionEnv := default
  { world := World.init ((∅ : AccountMap).insert I.codeOwner default) default
    blocks := #[⟨2 ^ 256 + 64, Array.replicate 64 (.byte 0), 1, .malloc⟩] }

def wrapCtx : Ctx := ⟨fun _ => none, [("p", [.int 256, .int 256])], []⟩

/-- The environment: `v9` a pointer `ptr 0 o` into the block, `v3` a `@p`. -/
def wrapEnv (o : Nat) : HEnv :=
  (({} : HEnv).insert 9 (.ptr 0 o)).insert 3 (.agg [.int 256 5, .int 256 6])

def isOk : IRes → Bool
  | .ok .. => true
  | _ => false

def isUb : IRes → Bool
  | .ub => true
  | _ => false

/-- `stepInst` of an instruction on `v9 = ptr 0 o`. -/
def wrapStep (o : Nat) (i : HInst) : IRes := stepInst wrapCtx default (wrapEnv o) wrapSt i

-- The range itself: `o + len = 2 ^ 256 - 1` resolves, one more is `ub`; a length too long is too.
example : wrapSt.range (.ptr 0 (2 ^ 256 - 33)) 32 = some (.at 0 (2 ^ 256 - 33)) := by decide +kernel
example : wrapSt.range (.ptr 0 (2 ^ 256 - 32)) 32 = none := by decide +kernel
example : wrapSt.range (.ptr 0 (2 ^ 256 - 33)) 33 = none := by decide +kernel
example : wrapSt.range (.ptr 0 (2 ^ 256 - 34)) 33 = some (.at 0 (2 ^ 256 - 34)) := by decide +kernel
-- `o = 2 ^ 256 + 1` is inside the block's `size` but past `2 ^ 256`: `ub`.
example : wrapSt.range (.ptr 0 (2 ^ 256 + 1)) 8 = none := by decide +kernel
-- A scalar `mload` and `mstore`.
example : isOk (wrapStep (2 ^ 256 - 33) (.base (.mload (.var 9) (.int 256)))) = true := by decide +kernel
example : isUb (wrapStep (2 ^ 256 - 32) (.base (.mload (.var 9) (.int 256)))) = true := by decide +kernel
example : isOk (wrapStep (2 ^ 256 - 33) (.base (.mstore (.var 9) (.imm 256 7) (.int 256)))) = true := by
  decide +kernel
example : isUb (wrapStep (2 ^ 256 - 32) (.base (.mstore (.var 9) (.imm 256 7) (.int 256)))) = true := by
  decide +kernel
-- An aggregate `mstore` and `mload` of the 64 bytes of `@p`: ending one byte below `2 ^ 256` is in
-- range, one byte more is `ub`.
example : isOk (wrapStep (2 ^ 256 - 65) (.base (.mstore (.var 9) (.var 3) (.struct "p")))) = true := by
  decide +kernel
example : isUb (wrapStep (2 ^ 256 - 64) (.base (.mstore (.var 9) (.var 3) (.struct "p")))) = true := by
  decide +kernel
example : isOk (wrapStep (2 ^ 256 - 65) (.base (.mload (.var 9) (.struct "p")))) = true := by
  decide +kernel
example : isUb (wrapStep (2 ^ 256 - 64) (.base (.mload (.var 9) (.struct "p")))) = true := by
  decide +kernel

/-! ### A pointer whose offset is not a word is `ub` to load

A typed 32-byte load of the 32 fragments of `ptr b o` gives the pointer at pointer and `i256` types
only if `o < 2 ^ 256` (no run stores a pointer that does not fit: every value a variable holds fits
its type), so a successful load always fits its type.  Otherwise it is `ub`, as a narrow word with
high bits is; at a narrow type it is `ub` whatever the offset is, a pointer being no narrow integer
(U2b). -/

/-- One block of the 32 cells of `ptr 0 o`. -/
def fragSt (o : Nat) : State :=
  let I : ExecutionEnv := default
  { world := World.init ((∅ : AccountMap).insert I.codeOwner default) default
    blocks := #[⟨32, (Val.ptr 0 o).cells.toArray, 1, .malloc⟩] }

/-- `stepInst` of an instruction on `v9 = ptr 0 0`, in the state `fragSt o`. -/
def fragStep (o : Nat) (i : HInst) : IRes := stepInst wrapCtx default (wrapEnv 0) (fragSt o) i

example : isOk (fragStep (2 ^ 256 - 1) (.base (.mload (.var 9) (.int 256)))) = true := by decide +kernel
example : isUb (fragStep (2 ^ 256) (.base (.mload (.var 9) (.int 256)))) = true := by decide +kernel
example : isOk (fragStep (2 ^ 256 - 1) (.base (.mload (.var 9) (.ptr (.int 256))))) = true := by
  decide +kernel
example : isUb (fragStep (2 ^ 256) (.base (.mload (.var 9) (.ptr (.int 256))))) = true := by
  decide +kernel
example : isUb (fragStep (2 ^ 256 + 5) (.base (.evm .mload [.var 9]))) = true := by decide +kernel
-- At a narrow type it is `ub`, whatever the offset is.
example : isUb (fragStep (2 ^ 256) (.base (.mload (.var 9) (.int 64)))) = true := by decide +kernel
example : isUb (fragStep 0 (.base (.mload (.var 9) (.int 64)))) = true := by decide +kernel
example : isUb (fragStep 0 (.base (.mload (.var 9) (.int 8)))) = true := by decide +kernel
example : isUb (fragStep 0 (.base (.mload (.var 9) (.int 1)))) = true := by decide +kernel
-- An aggregate `mload` has the same leaf rule.
example : isOk (fragStep (2 ^ 256 - 1) (.base (.mload (.var 9) (.array (.ptr (.int 256)) 1)))) = true := by
  decide +kernel
example : isUb (fragStep (2 ^ 256) (.base (.mload (.var 9) (.array (.ptr (.int 256)) 1)))) = true := by
  decide +kernel
example : isUb (fragStep 0 (.base (.mload (.var 9) (.array (.int 64) 1)))) = true := by decide +kernel

/-! ## `evm_udivo`, `evm_sdivo`, `bswap`

The input of EVM legalization (S7a).  Each is read by the H reader only (the machine IR's has none),
runs on the operand's word and width, and is rejected by `wfH`: Slice 1 has no lowering for any of
them (the machine IR has no such instruction; S7a expands them before the `source_ir` it reads). -/

-- Reading: both results, the operands, and the machine IR's reader that knows none of them.
#guard aggStmts "        (v1.i256, v2.i1) = evm_udivo 7.i256 2.i256;\n        evm_stop;\n" ==
  some [⟨[(1, i256), (2, .int 1)], .divOvf .udivo (k 7) (k 2)⟩]
#guard aggStmts "        (v1.i8, v2.i1) = evm_sdivo v0 -1.i8;\n        evm_stop;\n" ==
  some [⟨[(1, .int 8), (2, .int 1)], .divOvf .sdivo (v 0) (.imm 8 255)⟩]
#guard aggStmts "        v1.i64 = bswap v0;\n        evm_stop;\n" == some [⟨[(1, .int 64)], .bswap (v 0)⟩]
#guard (errOf (Fe.Sonatina.Parse.parseModule (aggMod "        (v1.i256, v2.i1) = evm_udivo 7.i256 2.i256;\n        evm_stop;\n"))).isSome
#guard (errOf (Fe.Sonatina.Parse.parseModule (aggMod "        (v1.i8, v2.i1) = evm_sdivo 7.i8 2.i8;\n        evm_stop;\n"))).isSome
#guard (errOf (Fe.Sonatina.Parse.parseModule (aggMod "        v1.i64 = bswap 7.i64;\n        evm_stop;\n"))).isSome
-- The reader takes the operand counts of the writer's forms and no other.
#guard (aggErr "        (v1.i256, v2.i1) = evm_udivo 7.i256;\n        evm_stop;\n").isSome
#guard (aggErr "        (v1.i256, v2.i1) = evm_sdivo 7.i256 2.i256 3.i256;\n        evm_stop;\n").isSome
#guard (aggErr "        v1.i64 = bswap 7.i64 8.i64;\n        evm_stop;\n").isSome
#guard (aggErr "        v1.i64 = bswap;\n        evm_stop;\n").isSome

/-- The value of `v` (an `iN`) as one byte: its low byte. -/
def lowByte (v : String) (ty : String) : String :=
  s!"        v80.{ty} = and {v} 255.{ty};\n        v81.i256 = zext v80 i256;\n" ++ ret1 "v81"

-- `evm_udivo`: the quotient, and the flag only for a zero divisor.
#guard aggOut apart ("        (v1.i256, v2.i1) = evm_udivo 7.i256 2.i256;\n" ++ ret1 "v1") == "return [3]"
#guard aggOut apart ("        (v1.i256, v2.i1) = evm_udivo 7.i256 2.i256;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [0]"
#guard aggOut apart ("        (v1.i256, v2.i1) = evm_udivo 7.i256 0.i256;\n" ++ ret1 "v1") == "return [0]"
#guard aggOut apart ("        (v1.i256, v2.i1) = evm_udivo 7.i256 0.i256;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [1]"
-- At a narrow width the operands are read at it; `-1.i8` is 255, unsigned.
#guard aggOut apart ("        (v1.i8, v2.i1) = evm_udivo -1.i8 2.i8;\n        v3.i256 = zext v1 i256;\n" ++ ret1 "v3") == "return [127]"
#guard aggOut apart ("        (v1.i8, v2.i1) = evm_udivo -1.i8 -1.i8;\n        v3.i256 = zext v1 i256;\n" ++ ret1 "v3") == "return [1]"
-- `evm_sdivo`: truncating signed quotient, flag for a zero divisor and for the minimum over `-1`.
#guard aggOut apart ("        (v1.i8, v2.i1) = evm_sdivo -7.i8 2.i8;\n        v3.i256 = zext v1 i256;\n" ++ ret1 "v3") == "return [253]"
#guard aggOut apart ("        (v1.i8, v2.i1) = evm_sdivo -7.i8 2.i8;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [0]"
#guard aggOut apart ("        (v1.i8, v2.i1) = evm_sdivo 5.i8 0.i8;\n        v3.i256 = zext v1 i256;\n" ++ ret1 "v3") == "return [0]"
#guard aggOut apart ("        (v1.i8, v2.i1) = evm_sdivo 5.i8 0.i8;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [1]"
-- the minimum over `-1` wraps to the minimum and sets the flag, at `i8` and at `i256`; the minimum
-- over 1, and the next value over `-1`, do not set it.
#guard aggOut apart ("        (v1.i8, v2.i1) = evm_sdivo -128.i8 -1.i8;\n        v3.i256 = zext v1 i256;\n" ++ ret1 "v3") == "return [128]"
#guard aggOut apart ("        (v1.i8, v2.i1) = evm_sdivo -128.i8 -1.i8;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [1]"
#guard aggOut apart ("        (v1.i8, v2.i1) = evm_sdivo -128.i8 1.i8;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [0]"
#guard aggOut apart ("        (v1.i8, v2.i1) = evm_sdivo -127.i8 -1.i8;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [0]"
#guard aggOut apart ("        (v1.i8, v2.i1) = evm_sdivo -127.i8 -1.i8;\n        v3.i256 = zext v1 i256;\n" ++ ret1 "v3") == "return [127]"
#guard aggOut apart ("        (v1.i256, v2.i1) = evm_sdivo -57896044618658097711785492504343953926634992332820282019728792003956564819968.i256 -1.i256;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [1]"
#guard aggOut apart ("        (v1.i256, v2.i1) = evm_sdivo -57896044618658097711785492504343953926634992332820282019728792003956564819968.i256 -1.i256;\n        v3.i256 = shr 255.i256 v1;\n" ++ ret1 "v3") == "return [1]"
-- Operands of two widths, or an aggregate, are stuck.
#guard stuckAgg "        (v1.i8, v2.i1) = evm_udivo 1.i8 1.i256;\n        evm_stop;\n"
#guard stuckAgg "        v3.@p = agg.make @p 1.i256 2.i256;\n        (v1.i256, v2.i1) = evm_sdivo v3 1.i256;\n        evm_stop;\n"
#guard stuckAgg "        v3.@p = agg.make @p 1.i256 2.i256;\n        (v1.i256, v2.i1) = evm_udivo 1.i256 v3;\n        evm_stop;\n"
-- A pointer operand is its word (at 256 bits): under `same`, a block at `0x80` divided by two.
#guard aggOut same ("        v3.*i256 = alloca i256;\n        (v1.i256, v2.i1) = evm_udivo v3 2.i256;\n" ++ ret1 "v1") == "return [64]"

-- `bswap`: the bytes reversed at 16 to 256 bits, unchanged at 8 and 1.
#guard aggOut apart ("        v1.i16 = bswap 258.i16;\n" ++ lowByte "v1" "i16") == "return [1]"
#guard aggOut apart ("        v1.i16 = bswap 258.i16;\n        v2.i16 = shr 8.i16 v1;\n" ++ lowByte "v2" "i16") == "return [2]"
#guard aggOut apart ("        v1.i32 = bswap 16909060.i32;\n" ++ lowByte "v1" "i32") == "return [1]"
#guard aggOut apart ("        v1.i32 = bswap 16909060.i32;\n        v2.i32 = shr 24.i32 v1;\n" ++ lowByte "v2" "i32") == "return [4]"
#guard aggOut apart ("        v1.i64 = bswap 1.i64;\n" ++ lowByte "v1" "i64") == "return [0]"
#guard aggOut apart ("        v1.i64 = bswap 1.i64;\n        v2.i64 = shr 56.i64 v1;\n" ++ lowByte "v2" "i64") == "return [1]"
#guard aggOut apart ("        v1.i128 = bswap 1.i128;\n        v2.i128 = shr 120.i128 v1;\n" ++ lowByte "v2" "i128") == "return [1]"
#guard aggOut apart ("        v1.i256 = bswap 1.i256;\n        v2.i256 = shr 248.i256 v1;\n" ++ lowByte "v2" "i256") == "return [1]"
#guard aggOut apart ("        v1.i256 = bswap 1.i256;\n" ++ lowByte "v1" "i256") == "return [0]"
#guard aggOut apart ("        v1.i8 = bswap -85.i8;\n        v2.i256 = zext v1 i256;\n" ++ ret1 "v2") == "return [171]"
#guard aggOut apart ("        v1.i1 = bswap 1.i1;\n        v2.i256 = zext v1 i256;\n" ++ ret1 "v2") == "return [1]"
#guard stuckAgg "        v3.@p = agg.make @p 1.i256 2.i256;\n        v1.i256 = bswap v3;\n        evm_stop;\n"
-- A pointer operand is its word (256 bits), as a result an integer.
#guard aggOut same ("        v3.*i256 = alloca i256;\n        v1.i256 = bswap v3;\n        v2.i256 = shr 248.i256 v1;\n" ++ lowByte "v2" "i256") == "return [128]"

-- `wfH` rejects each (Slice 1 has no lowering for any), with its own reason.
#guard reasons (aggMod "        (v1.i256, v2.i1) = evm_udivo 7.i256 2.i256;\n        evm_stop;\n") == ["divOvf"]
#guard reasons (aggMod "        (v1.i8, v2.i1) = evm_sdivo 7.i8 2.i8;\n        evm_stop;\n") == ["divOvf"]
#guard reasons (aggMod "        v1.i64 = bswap 7.i64;\n        evm_stop;\n") == ["bswap"]
#guard reasons (aggMod "        v1.i64 = bswap 7.i64;\n        v2.i256 = evm_msize;\n        evm_stop;\n") == ["bswap", "msize"]

/-! ## Objects (`obj.alloc`, `obj.proj`, `obj.index`, `obj.load`, `obj.store`; §3.5)

An `objref<T>` is a pointer into an object block, `obj.alloc` is `alloca` with every cell unwritten, a
load of an unwritten cell is `ub` (O1, O2, U2a), and an access through the word `0` or out of the
block is `ub` (U1).  The object instructions are the raw ones on the same pointer, with the added
`ub`. -/

/-- A module with the struct types the object tests use and one function that runs `body`. -/
def objMod (body : String) : String :=
  modText [tgt, "type @p = {i256, i256};", "type @e = {};", "type @s = {@p, i256};",
    "type @po = {objref<i256>, i256};", "type @qo = {@po, i256};", "type @n = {i8, i256};",
    "type @sa = {[i256; 2], i256};"]
    [prog body]

/-- A runtime section of the module text. -/
def hobj (text : String) : Object :=
  let m := (Parse.parseModule text).toOption.getD default
  let s : HSection := ⟨m, "main", [(".", 0, 0)]⟩
  ⟨s, s⟩

def objOut (o : Oracle) (body : String) : String := outcomeOf true o (hobj (objMod body))

def objStmtsWith (read : String → Except String HModule) (body : String) : Option (List HStmt) :=
  match read (objMod body) with
  | .ok m => m.funcs.head?.map fun f => f.blocks.flatMap (·.body)
  | .error _ => none

def objStmts (body : String) : Option (List HStmt) := objStmtsWith Parse.parseModule body

def objReadErr (body : String) : Option String := errOf (Parse.parseModule (objMod body))

/-- Why `wfH` rejects the module `objMod body`. -/
def objReasons (body : String) : List String := (wfReasons (hobj (objMod body)).runtime).map (·.1)

private def sps : Ty := .struct "p"
/-- An `objref<t>`. -/
private def oref (t : Ty) : Ty := .objRef t

-- Reading: the type of each object operand is its declared pointee, and `objref<T>` is `Ty.objRef`.
#guard objStmts "        v1.objref<@p> = obj.alloc @p;\n        evm_stop;\n" ==
  some [⟨[(1, oref sps)], .objAlloc sps⟩]
#guard objStmts "        v1.objref<[i256; 3]> = obj.alloc [i256; 3];\n        evm_stop;\n" ==
  some [⟨[(1, oref (.array i256 3))], .objAlloc (.array i256 3)⟩]
#guard objStmts "        v1.objref<@p> = obj.alloc @p;\n        v2.objref<i256> = obj.proj v1 1.i256;\n        evm_stop;\n" ==
  some [⟨[(1, oref sps)], .objAlloc sps⟩, ⟨[(2, oref i256)], .objProj sps (v 1) [k 1]⟩]
#guard objStmts "        v1.objref<@s> = obj.alloc @s;\n        v2.objref<i256> = obj.proj v1 0.i256 1.i256;\n        evm_stop;\n" ==
  some [⟨[(1, oref (.struct "s"))], .objAlloc (.struct "s")⟩,
    ⟨[(2, oref i256)], .objProj (.struct "s") (v 1) [k 0, k 1]⟩]
#guard objStmts "        v1.objref<[i256; 3]> = obj.alloc [i256; 3];\n        v2.objref<i256> = obj.index v1 v0;\n        evm_stop;\n" ==
  some [⟨[(1, oref (.array i256 3))], .objAlloc (.array i256 3)⟩,
    ⟨[(2, oref i256)], .objIndex (.array i256 3) (v 1) (v 0)⟩]
#guard objStmts "        v1.objref<i256> = obj.alloc i256;\n        v2.i256 = obj.load v1;\n        obj.store v1 v2;\n        evm_stop;\n" ==
  some [⟨[(1, oref i256)], .objAlloc i256⟩, ⟨[(2, i256)], .objLoad i256 (v 1)⟩,
    ⟨[], .objStore i256 (v 1) (v 2)⟩]
-- The machine IR's reader knows none of them.
#guard (errOf (Fe.Sonatina.Parse.parseModule (objMod "        v1.objref<@p> = obj.alloc @p;\n        evm_stop;\n"))).isSome
-- An operand that is not declared as an object reference, an undeclared one, an immediate, and the
-- operand counts of the writer's forms are errors.
#guard hasSub (objReadErr "        v1.*i256 = alloca i256;\n        v2.i256 = obj.load v1;\n        evm_stop;\n")
  "obj.load of v1, which is not declared as an object reference"
#guard hasSub (objReadErr "        v2.i256 = obj.load v1;\n        evm_stop;\n") "obj.load of the undeclared value v1"
#guard hasSub (objReadErr "        v2.i256 = obj.load 0.i256;\n        evm_stop;\n") "obj.load of the immediate 0.i256"
#guard (objReadErr "        v1.objref<@p> = obj.alloc @p;\n        v2.objref<i256> = obj.proj v1;\n        evm_stop;\n").isSome
#guard (objReadErr "        v1.objref<[i256; 3]> = obj.alloc [i256; 3];\n        v2.objref<i256> = obj.index v1 1.i256 2.i256;\n        evm_stop;\n").isSome
#guard (objReadErr "        v1.objref<i256> = obj.alloc i256;\n        obj.store v1;\n        evm_stop;\n").isSome
#guard (objReadErr "        v1.objref<i256> = obj.alloc;\n        evm_stop;\n").isSome
#guard (objReadErr "        v1.objref<i256> = obj.alloc i256 i256;\n        evm_stop;\n").isSome

-- A store and a load of a field: what was stored.
#guard objOut apart ("        v1.objref<@p> = obj.alloc @p;\n        v2.objref<i256> = obj.proj v1 1.i256;\n        obj.store v2 7.i256;\n        v3.i256 = obj.load v2;\n" ++ ret1 "v3") == "return [7]"
#guard objOut same ("        v1.objref<@p> = obj.alloc @p;\n        v2.objref<i256> = obj.proj v1 1.i256;\n        obj.store v2 7.i256;\n        v3.i256 = obj.load v2;\n" ++ ret1 "v3") == "return [7]"
-- The other field is another cell: unwritten, so `ub` to read (U2a, at both oracles).
#guard objOut apart "        v1.objref<@p> = obj.alloc @p;\n        v2.objref<i256> = obj.proj v1 1.i256;\n        obj.store v2 7.i256;\n        v4.objref<i256> = obj.proj v1 0.i256;\n        v5.i256 = obj.load v4;\n        evm_stop;\n" == "ub"
#guard objOut same "        v1.objref<@p> = obj.alloc @p;\n        v2.objref<i256> = obj.proj v1 1.i256;\n        obj.store v2 7.i256;\n        v4.objref<i256> = obj.proj v1 0.i256;\n        v5.i256 = obj.load v4;\n        evm_stop;\n" == "ub"
-- A fresh object is unwritten, whole or in part: loading any of it is `ub`; an aggregate load needs
-- every cell it spans.
#guard objOut apart "        v1.objref<i256> = obj.alloc i256;\n        v2.i256 = obj.load v1;\n        evm_stop;\n" == "ub"
#guard objOut apart "        v1.objref<@p> = obj.alloc @p;\n        v2.@p = obj.load v1;\n        evm_stop;\n" == "ub"
#guard objOut apart "        v1.objref<@p> = obj.alloc @p;\n        v2.objref<i256> = obj.proj v1 0.i256;\n        obj.store v2 3.i256;\n        v3.@p = obj.load v1;\n        evm_stop;\n" == "ub"
#guard objOut apart ("        v1.objref<@p> = obj.alloc @p;\n        v2.objref<i256> = obj.proj v1 0.i256;\n        obj.store v2 3.i256;\n        v4.objref<i256> = obj.proj v1 1.i256;\n        obj.store v4 4.i256;\n        v3.@p = obj.load v1;\n        v5.i256 = extract_value v3 1.i256;\n" ++ ret1 "v5") == "return [4]"
-- A store of an aggregate writes every cell: a load of it, and of each field.
#guard objOut apart ("        v1.objref<@p> = obj.alloc @p;\n        v2.@p = agg.make @p 5.i256 6.i256;\n        obj.store v1 v2;\n        v3.@p = obj.load v1;\n        v4.i256 = extract_value v3 0.i256;\n" ++ ret1 "v4") == "return [5]"
#guard objOut apart ("        v1.objref<@p> = obj.alloc @p;\n        v2.@p = agg.make @p 5.i256 6.i256;\n        obj.store v1 v2;\n        v3.objref<i256> = obj.proj v1 1.i256;\n        v4.i256 = obj.load v3;\n" ++ ret1 "v4") == "return [6]"
-- Nested structs: a path of two indices; a struct field is an object of its own.
#guard objOut apart ("        v1.objref<@s> = obj.alloc @s;\n        v2.objref<i256> = obj.proj v1 0.i256 1.i256;\n        obj.store v2 9.i256;\n        v3.i256 = obj.load v2;\n" ++ ret1 "v3") == "return [9]"
#guard objOut apart ("        v1.objref<@s> = obj.alloc @s;\n        v2.objref<@p> = obj.proj v1 0.i256;\n        v3.@p = agg.make @p 1.i256 2.i256;\n        obj.store v2 v3;\n        v4.objref<i256> = obj.proj v2 1.i256;\n        v5.i256 = obj.load v4;\n" ++ ret1 "v5") == "return [2]"
-- Arrays: `obj.index` with a constant and a variable index; an index not below the length gives a
-- word with no origin, so an access through it is `ub` (U4b, U1b), and `obj.index` itself does not
-- fault.
#guard objOut apart ("        v1.objref<[i256; 3]> = obj.alloc [i256; 3];\n        v2.objref<i256> = obj.index v1 2.i256;\n        obj.store v2 8.i256;\n        v4.i256 = obj.load v2;\n" ++ ret1 "v4") == "return [8]"
#guard objOut apart ("        v1.objref<[i256; 3]> = obj.alloc [i256; 3];\n        v0.i64 = add 1.i64 1.i64;\n        v2.objref<i256> = obj.index v1 v0;\n        obj.store v2 8.i256;\n        v3.objref<i256> = obj.index v1 2.i256;\n        v4.i256 = obj.load v3;\n" ++ ret1 "v4") == "return [8]"
#guard objOut apart "        v1.objref<[i256; 3]> = obj.alloc [i256; 3];\n        v2.objref<i256> = obj.index v1 3.i256;\n        evm_stop;\n" == "return []"
#guard objOut apart "        v1.objref<[i256; 3]> = obj.alloc [i256; 3];\n        v2.objref<i256> = obj.index v1 3.i256;\n        obj.store v2 1.i256;\n        evm_stop;\n" == "ub"
#guard objOut apart "        v1.objref<[i256; 3]> = obj.alloc [i256; 3];\n        v2.objref<i256> = obj.index v1 3.i256;\n        v3.i256 = obj.load v2;\n        evm_stop;\n" == "ub"
#guard isStuck (objOut apart "        v1.objref<[i256; 3]> = obj.alloc [i256; 3];\n        v2.objref<i256> = obj.index v1 3.i256;\n        v3.objref<i256> = obj.proj v2 0.i256;\n        evm_stop;\n")
-- An index past an array inside a larger object is out of bounds too, though its word lies inside the
-- object: the element after `[i256; 2]` is the next field, which is not reached through it.
#guard objOut apart ("        v0.objref<@sa> = obj.alloc @sa;\n        v1.objref<[i256; 2]> = obj.proj v0 0.i256;\n        v2.objref<i256> = obj.proj v0 1.i256;\n        obj.store v2 42.i256;\n        v3.objref<i256> = obj.index v1 1.i256;\n        obj.store v3 7.i256;\n        v4.i256 = obj.load v2;\n" ++ ret1 "v4") == "return [42]"
#guard objOut apart "        v0.objref<@sa> = obj.alloc @sa;\n        v1.objref<[i256; 2]> = obj.proj v0 0.i256;\n        v2.objref<i256> = obj.proj v0 1.i256;\n        obj.store v2 42.i256;\n        v3.objref<i256> = obj.index v1 2.i256;\n        v4.i256 = obj.load v3;\n        evm_stop;\n" == "ub"
#guard objOut same "        v0.objref<@sa> = obj.alloc @sa;\n        v1.objref<[i256; 2]> = obj.proj v0 0.i256;\n        v2.objref<i256> = obj.proj v0 1.i256;\n        obj.store v2 42.i256;\n        v3.objref<i256> = obj.index v1 2.i256;\n        v4.i256 = obj.load v3;\n        evm_stop;\n" == "ub"
#guard objOut apart "        v0.objref<@sa> = obj.alloc @sa;\n        v1.objref<[i256; 2]> = obj.proj v0 0.i256;\n        v2.objref<i256> = obj.proj v0 1.i256;\n        obj.store v2 42.i256;\n        v3.objref<i256> = obj.index v1 2.i256;\n        obj.store v3 99.i256;\n        evm_stop;\n" == "ub"
-- ... the same through a dynamic index.
#guard objOut apart "        v0.objref<@sa> = obj.alloc @sa;\n        v1.objref<[i256; 2]> = obj.proj v0 0.i256;\n        v5.i64 = add 1.i64 1.i64;\n        v3.objref<i256> = obj.index v1 v5;\n        v4.i256 = obj.load v3;\n        evm_stop;\n" == "ub"
-- Forming the reference is not `ub`, and neither is a projection of it, only the access.
#guard objOut apart "        v0.objref<@sa> = obj.alloc @sa;\n        v1.objref<[i256; 2]> = obj.proj v0 0.i256;\n        v3.objref<i256> = obj.index v1 2.i256;\n        evm_stop;\n" == "return []"
#guard objOut apart "        v1.objref<[@p; 2]> = obj.alloc [@p; 2];\n        v3.objref<@p> = obj.index v1 2.i256;\n        v4.objref<i256> = obj.proj v3 1.i256;\n        evm_stop;\n" == "return []"
#guard objOut apart "        v1.objref<[@p; 2]> = obj.alloc [@p; 2];\n        v3.objref<@p> = obj.index v1 2.i256;\n        v4.objref<i256> = obj.proj v3 1.i256;\n        v5.i256 = obj.load v4;\n        evm_stop;\n" == "ub"
-- The index is read as a word: `2 ^ 251` times 32 wraps to 0 in the address, but the index is not below
-- the length.
#guard objOut apart ("        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.objref<i256> = obj.index v1 0.i256;\n        obj.store v2 7.i256;\n        v3.objref<i256> = obj.index v1 3618502788666131106986593281521497120414687020801267626233049500247285301248.i256;\n        v4.i256 = obj.load v3;\n" ++ ret1 "v4") == "ub"
#guard objOut same "        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.objref<i256> = obj.index v1 0.i256;\n        obj.store v2 7.i256;\n        v3.objref<i256> = obj.index v1 3618502788666131106986593281521497120414687020801267626233049500247285301248.i256;\n        v4.i256 = obj.load v3;\n        evm_stop;\n" == "ub"
-- The word is the one `gep` gives: the address of the block plus the index times the element size,
-- and the same through further `obj.index` and `obj.proj`.  A reference out of bounds has the word
-- too, but no storage: materializing it is `ub` (the one way to observe the word; Sonatina gives
-- `obj.materialize.stack` a write effect, so no pass hoists it above the bounds check).
#guard objOut apart ("        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.objref<i256> = obj.index v1 1.i256;\n        v3.*i256 = obj.materialize.stack v2;\n        v4.i256 = ptr_to_int v3 i256;\n        v5.*[i256; 2] = obj.materialize.stack v1;\n        v6.i256 = ptr_to_int v5 i256;\n        v7.i256 = add v6 32.i256;\n        v8.i1 = eq v4 v7;\n        v9.i256 = zext v8 i256;\n" ++ ret1 "v9") == "return [1]"
#guard objOut same ("        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.objref<i256> = obj.index v1 1.i256;\n        v3.*i256 = obj.materialize.stack v2;\n        v4.i256 = ptr_to_int v3 i256;\n        v5.*[i256; 2] = obj.materialize.stack v1;\n        v6.i256 = ptr_to_int v5 i256;\n        v7.i256 = add v6 32.i256;\n        v8.i1 = eq v4 v7;\n        v9.i256 = zext v8 i256;\n" ++ ret1 "v9") == "return [1]"
#guard objOut apart ("        v1.objref<[@p; 2]> = obj.alloc [@p; 2];\n        v2.objref<@p> = obj.index v1 1.i256;\n        v3.objref<i256> = obj.proj v2 1.i256;\n        v4.*i256 = obj.materialize.stack v3;\n        v5.i256 = ptr_to_int v4 i256;\n        v6.*[@p; 2] = obj.materialize.stack v1;\n        v7.i256 = ptr_to_int v6 i256;\n        v8.i256 = add v7 96.i256;\n        v9.i1 = eq v5 v8;\n        v10.i256 = zext v9 i256;\n" ++ ret1 "v10") == "return [1]"
#guard objOut apart ("        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.objref<i256> = obj.index v1 2.i256;\n        v3.*i256 = obj.materialize.stack v2;\n        v4.i256 = ptr_to_int v3 i256;\n        v5.*[i256; 2] = obj.materialize.stack v1;\n        v6.i256 = ptr_to_int v5 i256;\n        v7.i256 = add v6 64.i256;\n        v8.i1 = eq v4 v7;\n        v9.i256 = zext v8 i256;\n" ++ ret1 "v9") == "ub"
#guard objOut same ("        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.objref<i256> = obj.index v1 2.i256;\n        v3.*i256 = obj.materialize.stack v2;\n        v4.i256 = ptr_to_int v3 i256;\n        v5.*[i256; 2] = obj.materialize.stack v1;\n        v6.i256 = ptr_to_int v5 i256;\n        v7.i256 = add v6 64.i256;\n        v8.i1 = eq v4 v7;\n        v9.i256 = zext v8 i256;\n" ++ ret1 "v9") == "ub"
#guard objOut apart ("        v1.objref<[@p; 2]> = obj.alloc [@p; 2];\n        v2.objref<@p> = obj.index v1 2.i256;\n        v3.objref<i256> = obj.proj v2 1.i256;\n        v4.*i256 = obj.materialize.stack v3;\n        v5.i256 = ptr_to_int v4 i256;\n        v6.*[@p; 2] = obj.materialize.stack v1;\n        v7.i256 = ptr_to_int v6 i256;\n        v8.i256 = add v7 160.i256;\n        v9.i1 = eq v5 v8;\n        v10.i256 = zext v9 i256;\n" ++ ret1 "v10") == "ub"
-- Review 78: the `uaddo` counterexample through the materialization.  A reference out of bounds at
-- `2 ^ 251` (word 8 when the array is at 8), materialized, cast to a word and added to a live pointer would
-- keep the live pointer's origin in a text where the reference is a word and lose it in the text where it
-- is a pointer: it is `ub` at the materialization, with every oracle, and the reference alone is not.
#guard objOut apart ("        v0.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.objref<i256> = obj.index v1 3618502788666131106986593281521497120414687020801267626233049500247285301248.i256;\n        v3.*i256 = obj.materialize.stack v2;\n        v4.*[i256; 2] = obj.materialize.stack v0;\n        v5.i256 = ptr_to_int v3 i256;\n        v6.i256 = add v4 v5;\n        v7.i256 = mload v6 i256;\n" ++ ret1 "v7") == "ub"
#guard objOut same ("        v0.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.objref<i256> = obj.index v1 3618502788666131106986593281521497120414687020801267626233049500247285301248.i256;\n        v3.*i256 = obj.materialize.stack v2;\n        v4.*[i256; 2] = obj.materialize.stack v0;\n        v5.i256 = ptr_to_int v3 i256;\n        v6.i256 = add v4 v5;\n        v7.i256 = mload v6 i256;\n" ++ ret1 "v7") == "ub"
#guard objOut apart "        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.objref<i256> = obj.index v1 2.i256;\n        v3.*i256 = obj.materialize.stack v2;\n        evm_stop;\n" == "ub"
#guard objOut apart "        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.objref<i256> = obj.index v1 2.i256;\n        evm_stop;\n" == "return []"
-- ... through `obj.proj` of it, and when the word lies inside the object (an index past an inner array).
#guard objOut apart "        v1.objref<[@p; 2]> = obj.alloc [@p; 2];\n        v2.objref<@p> = obj.index v1 2.i256;\n        v3.objref<i256> = obj.proj v2 1.i256;\n        v4.*i256 = obj.materialize.stack v3;\n        evm_stop;\n" == "ub"
#guard objOut same "        v0.objref<@sa> = obj.alloc @sa;\n        v1.objref<[i256; 2]> = obj.proj v0 0.i256;\n        v3.objref<i256> = obj.index v1 2.i256;\n        v4.*i256 = obj.materialize.stack v3;\n        evm_stop;\n" == "ub"
-- The reference hoisted above its bounds check and materialized in the branch taken only in bounds is
-- defined; materialized in the branch taken out of bounds it is `ub`.
#guard objOut apart "        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.i64 = add 1.i64 1.i64;\n        v3.objref<i256> = obj.index v1 v2;\n        v4.i1 = lt v2 2.i64;\n        br v4 block1 block2;\n    block1:\n        v5.*i256 = obj.materialize.stack v3;\n        evm_stop;\n    block2:\n        evm_stop;\n" == "return []"
#guard objOut apart "        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.i64 = add 1.i64 1.i64;\n        v3.objref<i256> = obj.index v1 v2;\n        v4.i1 = lt v2 3.i64;\n        br v4 block1 block2;\n    block1:\n        v5.*i256 = obj.materialize.stack v3;\n        evm_stop;\n    block2:\n        evm_stop;\n" == "ub"
-- The last element is in bounds: materialized and written through the raw pointer, the object reads it.
#guard objOut apart ("        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.objref<i256> = obj.index v1 1.i256;\n        v3.*i256 = obj.materialize.stack v2;\n        mstore v3 6.i256 i256;\n        v4.i256 = obj.load v2;\n" ++ ret1 "v4") == "return [6]"

-- A reference outside the array that the program does not follow does not change the run: it is
-- formed before the bounds check that guards the access (a pass may hoist `obj.index`), and the
-- access is in the branch that is taken only in bounds.
#guard objOut apart "        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.i64 = add 1.i64 1.i64;\n        v3.objref<i256> = obj.index v1 v2;\n        v4.i1 = lt v2 2.i64;\n        br v4 block1 block2;\n    block1:\n        v5.i256 = obj.load v3;\n        evm_stop;\n    block2:\n        evm_stop;\n" == "return []"
#guard objOut apart "        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.i64 = add 1.i64 1.i64;\n        v3.objref<i256> = obj.index v1 v2;\n        v4.i1 = lt v2 3.i64;\n        br v4 block1 block2;\n    block1:\n        v5.i256 = obj.load v3;\n        evm_stop;\n    block2:\n        evm_stop;\n" == "ub"
-- An object of an array of arrays: the element is an array; a store of it writes its elements.
#guard objOut apart ("        v1.objref<[[i256; 2]; 2]> = obj.alloc [[i256; 2]; 2];\n        v2.objref<[i256; 2]> = obj.index v1 1.i256;\n        v3.objref<i256> = obj.index v2 1.i256;\n        obj.store v3 5.i256;\n        v4.i256 = obj.load v3;\n" ++ ret1 "v4") == "return [5]"
-- A store of a value that does not fit the pointee type is stuck; so is `obj.proj` of a field that
-- is not there, `obj.index` of a struct, a load of a type that is not an H type.
#guard isStuck (objOut apart "        v1.objref<i256> = obj.alloc i256;\n        obj.store v1 1.i8;\n        evm_stop;\n")
#guard isStuck (objOut apart "        v1.objref<@p> = obj.alloc @p;\n        obj.store v1 1.i256;\n        evm_stop;\n")
#guard isStuck (objOut apart "        v1.objref<@p> = obj.alloc @p;\n        v2.objref<i256> = obj.proj v1 2.i256;\n        evm_stop;\n")
#guard isStuck (objOut apart "        v1.objref<@p> = obj.alloc @p;\n        v2.objref<i256> = obj.index v1 0.i256;\n        evm_stop;\n")
#guard isStuck (objOut apart "        v1.objref<unit> = obj.alloc unit;\n        v2.unit = obj.load v1;\n        evm_stop;\n")
#guard isStuck (objOut apart "        v1.objref<@zz> = obj.alloc @zz;\n        evm_stop;\n")
-- An aggregate where an object is expected is stuck, as an aggregate is for every scalar operand.
#guard isStuck (objOut apart "        v1.@p = agg.make @p 1.i256 2.i256;\n        v2.i256 = obj.load v1;\n        evm_stop;\n")
-- The empty object has no cells to write: loading it is not `ub`, at any address word.
#guard objOut apart "        v1.objref<@e> = obj.alloc @e;\n        v2.@e = obj.load v1;\n        evm_stop;\n" == "return []"
#guard objOut same "        v1.objref<@e> = obj.alloc @e;\n        v2.@e = obj.load v1;\n        evm_stop;\n" == "return []"
-- A narrow pointee: stored and loaded at its width, a word with upper bits is U2b, as a raw load.
#guard objOut apart ("        v1.objref<i8> = obj.alloc i8;\n        obj.store v1 -3.i8;\n        v2.i8 = obj.load v1;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [253]"
#guard objOut apart ("        v1.objref<@n> = obj.alloc @n;\n        v2.@n = agg.make @n 100.i8 77.i256;\n        obj.store v1 v2;\n        v3.@n = obj.load v1;\n        v4.i256 = extract_value v3 1.i256;\n" ++ ret1 "v4") == "return [77]"
-- Through the word `0` (what `zero.objref<T>` is) every access is `ub` (U1b), a field too.
#guard objOut apart "        v1.@qo = agg.make @qo zero.@po 1.i256;\n        v2.@po = extract_value v1 0.i256;\n        v3.objref<i256> = extract_value v2 0.i256;\n        v4.i256 = obj.load v3;\n        evm_stop;\n" == "ub"
#guard objOut apart "        v1.@qo = agg.make @qo zero.@po 1.i256;\n        v2.@po = extract_value v1 0.i256;\n        v3.objref<i256> = extract_value v2 0.i256;\n        obj.store v3 1.i256;\n        evm_stop;\n" == "ub"
-- A reference stored in an object and loaded back keeps its origin (E3): the object it names is
-- the same.
#guard objOut apart ("        v1.objref<i256> = obj.alloc i256;\n        v2.objref<@po> = obj.alloc @po;\n        v3.@po = agg.make @po v1 7.i256;\n        obj.store v2 v3;\n        v4.@po = obj.load v2;\n        v5.objref<i256> = extract_value v4 0.i256;\n        obj.store v5 4.i256;\n        v6.i256 = obj.load v1;\n" ++ ret1 "v6") == "return [4]"
#guard objOut same ("        v1.objref<i256> = obj.alloc i256;\n        v2.objref<@po> = obj.alloc @po;\n        v3.@po = agg.make @po v1 7.i256;\n        obj.store v2 v3;\n        v4.@po = obj.load v2;\n        v5.objref<i256> = extract_value v4 0.i256;\n        obj.store v5 4.i256;\n        v6.i256 = obj.load v1;\n" ++ ret1 "v6") == "return [4]"
-- Through a field that holds a reference (`obj.proj` to a field of type `objref<i256>`), load it.
#guard objOut apart ("        v1.objref<i256> = obj.alloc i256;\n        obj.store v1 6.i256;\n        v2.objref<@po> = obj.alloc @po;\n        v3.objref<objref<i256>> = obj.proj v2 0.i256;\n        obj.store v3 v1;\n        v4.objref<i256> = obj.load v3;\n        v5.i256 = obj.load v4;\n" ++ ret1 "v5") == "return [6]"
-- Objects are blocks that never die, and distinct ones are distinct (`same` gives them one word).
#guard objOut same ("        v1.objref<i256> = obj.alloc i256;\n        v2.objref<i256> = obj.alloc i256;\n        obj.store v1 1.i256;\n        obj.store v2 2.i256;\n        v3.i256 = obj.load v1;\n" ++ ret1 "v3") == "return [1]"
-- An object reference crosses calls as an argument and as a result; a callee's `obj.store` through
-- an argument is seen by the caller, a callee's object lives on in the caller (blocks never die).
def objCall (body : String) : String := modText [tgt] [
  "func private %get(v0.objref<i256>) -> i256 {\n    block0:\n        v1.i256 = obj.load v0;\n        return v1;\n}\n",
  "func private %set(v0.objref<i256>) {\n    block0:\n        obj.store v0 5.i256;\n        return;\n}\n",
  "func private %mk() -> objref<i256> {\n    block0:\n        v0.objref<i256> = obj.alloc i256;\n        obj.store v0 9.i256;\n        return v0;\n}\n",
  prog body]
#guard outcomeOf true apart (hobj (objCall ("        v1.objref<i256> = call %mk;\n        v2.i256 = call %get v1;\n" ++ ret1 "v2"))) == "return [9]"
#guard outcomeOf true same (hobj (objCall ("        v1.objref<i256> = call %mk;\n        v2.i256 = call %get v1;\n" ++ ret1 "v2"))) == "return [9]"
#guard outcomeOf true apart (hobj (objCall ("        v1.objref<i256> = obj.alloc i256;\n        call %set v1;\n        v2.i256 = obj.load v1;\n" ++ ret1 "v2"))) == "return [5]"
-- ... and an argument not written is `ub` where the callee loads it.
#guard outcomeOf true apart (hobj (objCall "        v1.objref<i256> = obj.alloc i256;\n        v2.i256 = call %get v1;\n        evm_stop;\n")) == "ub"
-- `obj.materialize.stack p` is the raw pointer to the object (`*T` for `p : objref<T>`; S4d aliases
-- it to `p`).  A raw read of an unwritten cell through it is the fresh byte (R2, R3), a raw write
-- writes it: the object instructions then read what the raw ones wrote (the design's raw access, O2
-- only constrains `obj.load`).
#guard objStmts "        v1.objref<@p> = obj.alloc @p;\n        v2.*@p = obj.materialize.stack v1;\n        evm_stop;\n" ==
  some [⟨[(1, oref sps)], .objAlloc sps⟩, ⟨[(2, .ptr sps)], .objMaterializeStack sps (v 1)⟩]
#guard objOut apart ("        v1.objref<@p> = obj.alloc @p;\n        v2.*@p = obj.materialize.stack v1;\n        v4.i256 = mload v2 i256;\n        v5.i256 = and v4 255.i256;\n" ++ ret1 "v5") == "return [171]"
#guard objOut apart "        v1.objref<@p> = obj.alloc @p;\n        v3.objref<i256> = obj.proj v1 0.i256;\n        v4.i256 = obj.load v3;\n        evm_stop;\n" == "ub"
#guard objOut apart ("        v1.objref<@p> = obj.alloc @p;\n        v2.*@p = obj.materialize.stack v1;\n        mstore v2 5.i256 i256;\n        v4.objref<i256> = obj.proj v1 0.i256;\n        v5.i256 = obj.load v4;\n" ++ ret1 "v5") == "return [5]"
#guard objOut apart "        v1.objref<@p> = obj.alloc @p;\n        v2.*@p = obj.materialize.stack v1;\n        mstore v2 5.i256 i256;\n        v4.objref<i256> = obj.proj v1 1.i256;\n        v5.i256 = obj.load v4;\n        evm_stop;\n" == "ub"
-- The pointer is the object's own: the same word, and the same origin when stored and loaded back.
#guard objOut apart ("        v1.objref<@p> = obj.alloc @p;\n        v2.*@p = obj.materialize.stack v1;\n        v3.i256 = ptr_to_int v2 i256;\n        v4.*@p = int_to_ptr v3 *@p;\n        v5.i256 = mload v4 i256;\n        v6.i256 = and v5 255.i256;\n" ++ ret1 "v6") == "return [171]"
#guard objOut same ("        v1.objref<i256> = obj.alloc i256;\n        v2.*i256 = obj.materialize.stack v1;\n        v3.i256 = ptr_to_int v2 i256;\n        v4.i1 = eq v3 v3;\n        v5.i256 = zext v4 i256;\n" ++ ret1 "v5") == "return [1]"
-- A raw write of fewer bytes than a cell does not write the cell (`evm_mstore8` writes one byte).
#guard objOut apart "        v1.objref<i256> = obj.alloc i256;\n        v2.*i256 = obj.materialize.stack v1;\n        v3.i256 = ptr_to_int v2 i256;\n        evm_mstore8 v3 5.i256;\n        v4.i256 = obj.load v1;\n        evm_stop;\n" == "ub"
-- A raw write puts the word's bytes in the cell, so `obj.load` at a narrow type of a word with upper
-- bits is U2b: `ub`, as the raw narrow load of it is.
#guard objOut apart "        v1.objref<i8> = obj.alloc i8;\n        v2.*i8 = obj.materialize.stack v1;\n        mstore v2 256.i256 i256;\n        v4.i8 = obj.load v1;\n        evm_stop;\n" == "ub"
#guard objOut apart ("        v1.objref<i8> = obj.alloc i8;\n        v2.*i8 = obj.materialize.stack v1;\n        mstore v2 255.i256 i256;\n        v4.i8 = obj.load v1;\n        v5.i256 = zext v4 i256;\n" ++ ret1 "v5") == "return [255]"
-- The copy of code into an object (S3's `const_data`: `evm_code_copy` of `obj.materialize.stack`)
-- writes the cells it covers: the whole object, then `obj.load` succeeds; a prefix of cells, then
-- the next is unwritten; fewer bytes than a cell, and the cell is not written.
#guard objOut apart ("        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.*[i256; 2] = obj.materialize.stack v1;\n        v3.i256 = evm_code_size;\n        evm_code_copy v2 v3 64.i256;\n        v4.objref<i256> = obj.index v1 1.i256;\n        v5.i256 = obj.load v4;\n" ++ ret1 "v5") == "return [0]"
#guard objOut apart ("        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.*[i256; 2] = obj.materialize.stack v1;\n        v3.i256 = evm_code_size;\n        evm_code_copy v2 v3 32.i256;\n        v4.objref<i256> = obj.index v1 0.i256;\n        v5.i256 = obj.load v4;\n" ++ ret1 "v5") == "return [0]"
#guard objOut apart "        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.*[i256; 2] = obj.materialize.stack v1;\n        v3.i256 = evm_code_size;\n        evm_code_copy v2 v3 32.i256;\n        v4.objref<i256> = obj.index v1 1.i256;\n        v5.i256 = obj.load v4;\n        evm_stop;\n" == "ub"
#guard objOut apart "        v1.objref<[i256; 2]> = obj.alloc [i256; 2];\n        v2.*[i256; 2] = obj.materialize.stack v1;\n        v3.i256 = evm_code_size;\n        evm_code_copy v2 v3 16.i256;\n        v4.i256 = obj.load v1;\n        evm_stop;\n" == "ub"
-- The reader rejects an operand that is no object reference, one that is undeclared or an immediate,
-- a result that is not `*T` for the operand's `objref<T>`, and the wrong operand counts.
#guard hasSub (objReadErr "        v1.*i256 = alloca i256;\n        v2.*i256 = obj.materialize.stack v1;\n        evm_stop;\n")
  "obj.materialize.stack of v1, which is not declared as an object reference"
#guard hasSub (objReadErr "        v2.*i256 = obj.materialize.stack v1;\n        evm_stop;\n") "obj.materialize.stack of the undeclared value v1"
#guard hasSub (objReadErr "        v2.*i256 = obj.materialize.stack 0.i256;\n        evm_stop;\n") "obj.materialize.stack of the immediate 0.i256"
#guard hasSub (objReadErr "        v1.objref<i256> = obj.alloc i256;\n        v2.i256 = obj.materialize.stack v1;\n        evm_stop;\n")
  "obj.materialize.stack must define one value of type *"
#guard hasSub (objReadErr "        v1.objref<@p> = obj.alloc @p;\n        v2.*i256 = obj.materialize.stack v1;\n        evm_stop;\n")
  "obj.materialize.stack must define one value of type *"
#guard hasSub (objReadErr "        v1.objref<i256> = obj.alloc i256;\n        obj.materialize.stack v1;\n        evm_stop;\n")
  "obj.materialize.stack must define one value of type *"
#guard (objReadErr "        v1.objref<i256> = obj.alloc i256;\n        v2.*i256 = obj.materialize.stack;\n        evm_stop;\n").isSome
#guard (objReadErr "        v1.objref<i256> = obj.alloc i256;\n        v2.*i256 = obj.materialize.stack v1 v1;\n        evm_stop;\n").isSome
-- The null reference (`zero.objref<T>`, the word `0`) is a word with no origin as an out-of-bounds one
-- is, and H cannot tell them apart, so its materialization is `ub` too (review 78).  Sonatina does not list
-- the materialization of a null reference as undefined (U1 is the access): H over-approximates there.
-- Forming and passing the null reference is not `ub`; every access through it is.
#guard objOut apart "        v1.@qo = agg.make @qo zero.@po 1.i256;\n        v2.@po = extract_value v1 0.i256;\n        v3.objref<i256> = extract_value v2 0.i256;\n        evm_stop;\n" == "return []"
#guard objOut apart "        v1.@qo = agg.make @qo zero.@po 1.i256;\n        v2.@po = extract_value v1 0.i256;\n        v3.objref<i256> = extract_value v2 0.i256;\n        v4.i256 = obj.load v3;\n        evm_stop;\n" == "ub"
#guard objOut apart "        v1.@qo = agg.make @qo zero.@po 1.i256;\n        v2.@po = extract_value v1 0.i256;\n        v3.objref<i256> = extract_value v2 0.i256;\n        v4.*i256 = obj.materialize.stack v3;\n        v5.i256 = mload v4 i256;\n        evm_stop;\n" == "ub"
#guard objOut apart ("        v1.@qo = agg.make @qo zero.@po 1.i256;\n        v2.@po = extract_value v1 0.i256;\n        v3.objref<i256> = extract_value v2 0.i256;\n        v4.*i256 = obj.materialize.stack v3;\n        v5.i256 = ptr_to_int v4 i256;\n" ++ ret1 "v5") == "ub"
-- A copy inside memory copies the cells (fragments included) and writes them: an unwritten object
-- byte is copied as a written byte of the same value (a write of a cell sets its init bit, §3.5,
-- and a block that is not an object has no unwritten cell, R1).  So copying an unwritten object
-- over another gives its bytes, which `obj.load` then reads (`apart`: fresh bytes `0xab`).
#guard objOut apart ("        v1.objref<i256> = obj.alloc i256;\n        v2.objref<i256> = obj.alloc i256;\n        v3.*i256 = obj.materialize.stack v1;\n        v4.*i256 = obj.materialize.stack v2;\n        v6.i256 = ptr_to_int v3 i256;\n        v7.i256 = ptr_to_int v4 i256;\n        obj.store v2 5.i256;\n        evm_mcopy v7 v6 32.i256;\n        v5.i256 = obj.load v2;\n" ++ ret1 "v5") == "return [171]"
#guard objOut same ("        v1.objref<i256> = obj.alloc i256;\n        v2.objref<i256> = obj.alloc i256;\n        v3.*i256 = obj.materialize.stack v1;\n        v4.*i256 = obj.materialize.stack v2;\n        v6.i256 = ptr_to_int v3 i256;\n        v7.i256 = ptr_to_int v4 i256;\n        obj.store v2 5.i256;\n        evm_mcopy v7 v6 32.i256;\n        v5.i256 = obj.load v2;\n" ++ ret1 "v5") == "return [0]"
#guard objOut apart ("        v1.objref<i256> = obj.alloc i256;\n        v2.objref<i256> = obj.alloc i256;\n        v3.*i256 = obj.materialize.stack v1;\n        v4.*i256 = obj.materialize.stack v2;\n        v6.i256 = ptr_to_int v3 i256;\n        v7.i256 = ptr_to_int v4 i256;\n        obj.store v1 6.i256;\n        evm_mcopy v7 v6 32.i256;\n        v5.i256 = obj.load v2;\n" ++ ret1 "v5") == "return [6]"
-- Half a cell copied does not write the cell.
#guard objOut apart "        v1.objref<i256> = obj.alloc i256;\n        v2.objref<i256> = obj.alloc i256;\n        v3.*i256 = obj.materialize.stack v1;\n        v4.*i256 = obj.materialize.stack v2;\n        v6.i256 = ptr_to_int v3 i256;\n        v7.i256 = ptr_to_int v4 i256;\n        evm_mcopy v7 v6 16.i256;\n        v5.i256 = obj.load v2;\n        evm_stop;\n" == "ub"
example : MByte.init (.unw 7) = .byte 7 := rfl
example : MByte.init (.byte 7) = .byte 7 := rfl
example : MByte.init (.frag 1 2 3) = .frag 1 2 3 := rfl
-- `wfH` rejects each (no object instruction is in the dialect S4d's output has), and each
-- declaration of an `objref<T>` (it is no `Ty.value`).
#guard objReasons "        v1.objref<@p> = obj.alloc @p;\n        evm_stop;\n" == ["aggregateValue", "object"]
#guard objReasons "        v1.objref<@p> = obj.alloc @p;\n        v2.objref<i256> = obj.proj v1 1.i256;\n        v3.i256 = obj.load v2;\n        obj.store v2 4.i256;\n        evm_stop;\n" ==
  ["aggregateValue", "aggregateValue", "object", "object", "object", "object"]
#guard objReasons "        v1.objref<[i256; 3]> = obj.alloc [i256; 3];\n        v2.objref<i256> = obj.index v1 1.i256;\n        evm_stop;\n" ==
  ["aggregateValue", "aggregateValue", "object", "object"]
#guard objReasons "        v1.objref<i256> = obj.alloc i256;\n        v2.*i256 = obj.materialize.stack v1;\n        evm_stop;\n" ==
  ["aggregateValue", "object", "object"]

/-! ### `obj.alloc` is not in the heap budget

An `evm_malloc` that would bring `heapReq` to `2 ^ 255` ends the run `exhausted`; an `obj.alloc` at the
same state does not (as `alloca` does not), whatever its size (`s3/h1/HANDOFF.md`). -/

/-- The state with `heapReq` 64 bytes below the budget. -/
def nearBudget : State :=
  let I : ExecutionEnv := default
  { world := World.init ((∅ : AccountMap).insert I.codeOwner default) default
    heapReq := heapBudget - 64 }

/-- Run `body` in `nearBudget`: whether it halts exhausted, or what is left of the budget. -/
def budgetRun (body : List HStmt) : String :=
  let S := sec [func "main" [blk 0 body stop]] [("p", [.int 256, .int 256])]
  match S.module.func? "main" with
  | none => "no main"
  | some f => match runBody S apart default f 0 100 0 {} body nearBudget with
    | .ok (_, st) => s!"ok {st.heapReq == heapBudget - 64} {st.blocks.size}"
    | .halt .exhausted _ => "exhausted"
    | .halt .. => "halt"
    | .stuck w => s!"stuck {w}"
    | _ => "other"

#guard budgetRun [⟨[(1, .ptr i256)], .base (.malloc (k 64))⟩] == "exhausted"
#guard budgetRun [⟨[(1, .ptr i256)], .base (.malloc (k 32))⟩] == "ok false 1"
#guard budgetRun [⟨[(1, oref sps)], .objAlloc sps⟩] == "ok true 1"
#guard budgetRun [⟨[(1, oref sps)], .objAlloc sps⟩, ⟨[(2, oref sps)], .objAlloc sps⟩] == "ok true 2"
#guard budgetRun [⟨[(1, .ptr sps)], .base (.alloca sps)⟩] == "ok true 1"
-- The objects left `heapReq` where it was, so an `evm_malloc` of the last 64 bytes still exhausts it.
#guard budgetRun [⟨[(1, oref sps)], .objAlloc sps⟩, ⟨[(2, .ptr i256)], .base (.malloc (k 64))⟩] == "exhausted"

/-! ## `uaddo` and `usubo` keep a pointer's origin, as `add` and `sub` do

The first result of `uaddo` and `usubo` is what `add` and `sub` give for the same operands (a
pointer plus an integer is a pointer), and the flag is on the words, as before: Sonatina's EVM
legalization rewrites them to `add`/`sub` and a comparison, and the rewrite is a refinement. -/

/-- A word of which block `0` is at address `1`, so that a sum with it lands inside block `1`. -/
def low : Oracle := { addr := fun i => if i.id == 0 then 1 else 2 ^ 200 * (i.id + 1), fresh := fun _ _ => 0xab }

/-- Block `0` (`v1`, a word) and block `1` (`v2`, two words), as integers `v3`, `v4`. -/
def ovfPre : String :=
  "        v1.*i256 = alloca i256;\n        v2.*[i256; 2] = alloca [i256; 2];\n        v3.i256 = ptr_to_int v1 i256;\n        v4.i256 = ptr_to_int v2 i256;\n"

/-- Add `v4` to the sum `v5`, and read through it. -/
def ovfUse : String :=
  "        v7.i256 = add v4 v5;\n        v8.*i256 = int_to_ptr v7 *i256;\n        v9.i256 = mload v8 i256;\n        v10.i256 = and v9 255.i256;\n"

-- The pointer plus the pointer is an integer: reading through it is `ub`, whether the sum is
-- `uaddo`'s or `add`'s.  (It was defined with `uaddo`, as an integer plus a pointer.)
#guard outcome low (prog (ovfPre ++ "        (v5.i256, v6.i1) = uaddo v3 0.i256;\n" ++ ovfUse ++ ret1 "v10")) == "ub"
#guard outcome low (prog (ovfPre ++ "        v5.i256 = add v3 0.i256;\n        v6.i1 = lt v5 v3;\n" ++ ovfUse ++ ret1 "v10")) == "ub"
-- The same two runs agree where the sum is a pointer: `usubo`/`sub` of an integer from a pointer.
#guard outcome low (prog (ovfPre ++ "        (v5.i256, v6.i1) = usubo v3 0.i256;\n        v8.*i256 = int_to_ptr v5 *i256;\n        v9.i256 = mload v8 i256;\n        v10.i256 = and v9 255.i256;\n" ++ ret1 "v10")) == "return [171]"
#guard outcome low (prog (ovfPre ++ "        v5.i256 = sub v3 0.i256;\n        v6.i1 = lt v3 0.i256;\n        v8.*i256 = int_to_ptr v5 *i256;\n        v9.i256 = mload v8 i256;\n        v10.i256 = and v9 255.i256;\n" ++ ret1 "v10")) == "return [171]"
-- A sum that wraps keeps the pointer: `p + (2^256 - 1)` then `+ 1` is `p` again, and the flag is the
-- carry of the words (block `0` is at address `1`, so it carries).
#guard outcome low (prog (ovfPre ++ "        (v5.i256, v6.i1) = uaddo v3 -1.i256;\n        v7.i256 = add v5 1.i256;\n        v8.*i256 = int_to_ptr v7 *i256;\n        v9.i256 = mload v8 i256;\n        v10.i256 = and v9 255.i256;\n" ++ ret1 "v10")) == "return [171]"
#guard outcome low (prog (ovfPre ++ "        (v5.i256, v6.i1) = uaddo v3 -1.i256;\n        v7.i256 = zext v6 i256;\n" ++ ret1 "v7")) == "return [1]"
#guard outcome apart (prog (ovfPre ++ "        (v5.i256, v6.i1) = uaddo v3 1.i256;\n        v7.i256 = zext v6 i256;\n" ++ ret1 "v7")) == "return [0]"
-- Subtracting a larger integer borrows: the flag is `lt`, on the words.
#guard outcome low (prog (ovfPre ++ "        (v5.i256, v6.i1) = usubo v3 2.i256;\n        v7.i256 = zext v6 i256;\n" ++ ret1 "v7")) == "return [1]"
#guard outcome low (prog (ovfPre ++ "        (v5.i256, v6.i1) = usubo v3 1.i256;\n        v7.i256 = zext v6 i256;\n" ++ ret1 "v7")) == "return [0]"
-- An integer minus a pointer, and `umulo` and `smulo`, give integers (reading through them is `ub`).
#guard outcome low (prog (ovfPre ++ "        (v5.i256, v6.i1) = usubo 5.i256 v3;\n        v8.*i256 = int_to_ptr v5 *i256;\n        v9.i256 = mload v8 i256;\n        evm_stop;\n")) == "ub"
#guard outcome low (prog (ovfPre ++ "        (v5.i256, v6.i1) = umulo v3 1.i256;\n        v8.*i256 = int_to_ptr v5 *i256;\n        v9.i256 = mload v8 i256;\n        evm_stop;\n")) == "ub"
#guard outcome low (prog (ovfPre ++ "        (v5.i256, v6.i1) = smulo v3 1.i256;\n        v8.*i256 = int_to_ptr v5 *i256;\n        v9.i256 = mload v8 i256;\n        evm_stop;\n")) == "ub"
-- `saddo` and `ssubo` are `add` and `sub` too (the signed legalization writes them so): the pointer is
-- kept, the flag is the signed overflow of the words.
#guard outcome low (prog (ovfPre ++ "        (v5.i256, v6.i1) = saddo v3 0.i256;\n        v8.*i256 = int_to_ptr v5 *i256;\n        v9.i256 = mload v8 i256;\n        v10.i256 = and v9 255.i256;\n" ++ ret1 "v10")) == "return [171]"
#guard outcome low (prog (ovfPre ++ "        (v5.i256, v6.i1) = ssubo v3 0.i256;\n        v8.*i256 = int_to_ptr v5 *i256;\n        v9.i256 = mload v8 i256;\n        v10.i256 = and v9 255.i256;\n" ++ ret1 "v10")) == "return [171]"
#guard outcome low (prog (ovfPre ++ "        (v5.i256, v6.i1) = saddo v3 0.i256;\n" ++ ovfUse ++ ret1 "v10")) == "ub"
#guard outcome apart (prog ("        (v5.i256, v6.i1) = saddo 57896044618658097711785492504343953926634992332820282019728792003956564819967.i256 1.i256;\n        v7.i256 = zext v6 i256;\n" ++ ret1 "v7")) == "return [1]"
#guard outcome apart (prog ("        (v5.i256, v6.i1) = saddo -1.i256 1.i256;\n        v7.i256 = zext v6 i256;\n" ++ ret1 "v7")) == "return [0]"
#guard outcome apart (prog ("        (v5.i256, v6.i1) = saddo -1.i256 1.i256;\n" ++ ret1 "v5")) == "return [0]"
#guard outcome apart (prog ("        (v5.i8, v6.i1) = ssubo -128.i8 1.i8;\n        v7.i256 = zext v6 i256;\n" ++ ret1 "v7")) == "return [1]"
#guard outcome apart (prog ("        (v5.i8, v6.i1) = ssubo -128.i8 1.i8;\n        v7.i256 = zext v5 i256;\n" ++ ret1 "v7")) == "return [127]"
-- Two integers: the sum and the flag as before.
#guard outcome apart (prog ("        (v5.i256, v6.i1) = uaddo 255.i256 1.i256;\n" ++ ret1 "v5")) == "return [0]"
#guard outcome apart (prog ("        (v5.i8, v6.i1) = uaddo -1.i8 1.i8;\n        v7.i256 = zext v5 i256;\n" ++ ret1 "v7")) == "return [0]"
#guard outcome apart (prog ("        (v5.i8, v6.i1) = uaddo -1.i8 1.i8;\n        v7.i256 = zext v6 i256;\n" ++ ret1 "v7")) == "return [1]"
#guard outcome apart (prog ("        (v5.i256, v6.i1) = usubo 0.i256 1.i256;\n" ++ ret1 "v5")) == "return [255]"

/-! ## Enums, E1: declarations, tag types, tag immediates, default-less tables

An enum is carried in the struct table (`enumEntry`): its entry names its tag width and one struct per
variant; a value of its type is `[tag, variant's fields]`, an `enumtag(@E)` is the integer of the
tag's width, and a table over tags without a default has an arm for every variant. -/

def enumDecls : List String :=
  [tgt, "type @p = {i256, i256};", "type @e2 = enum {", "    #a,", "    #b(i256),", "};",
   "type @e3 = enum {", "    #x,", "    #y(i8, @p),", "    #z,", "};",
   "type @w = {@e3, i256};"]

def enumFn (hdr body : String) : String := s!"func private %f({hdr}) \{\n    block0:\n{body}}\n"

def enumRead (body : String) : Except String HModule :=
  Parse.parseModule (modText enumDecls [enumFn "v0.enumtag(@e3)" body])

private def tableBody (table : String) (scrut := "v0") : String :=
  s!"        br_table {scrut} {table};\n    block1:\n        evm_stop;\n    block2:\n        evm_stop;\n    block3:\n        evm_stop;\n"

-- The declarations are in the struct table: `e3` has three variants, so tags of 8 bits; `e2` has two, 1 bit.
#guard match enumRead (tableBody "(0.enumtag(@e3) block1) (1.enumtag(@e3) block2) (2.enumtag(@e3) block3)") with
  | .ok m => m.structs.lookup "e3" == some [.int 8, .struct "e3#0", .struct "e3#1", .struct "e3#2"] &&
      m.structs.lookup "e3#1" == some [.int 8, .struct "p"] && m.structs.lookup "e3#0" == some [] &&
      m.structs.lookup "e2" == some [.int 1, .struct "e2#0", .struct "e2#1"] &&
      m.structs.lookup "e2#1" == some [.int 256] && enumTagBits m.structs "e3" == some 8 &&
      enumTagBits m.structs "e2" == some 1 && enumTagBits m.structs "p" == none &&
      enumTagBits m.structs "w" == none
  | .error _ => false
#guard tagBits 1 == 1 && tagBits 2 == 1 && tagBits 3 == 8 && tagBits 256 == 8 && tagBits 257 == 16
#guard tagBits 65537 == 32
-- The tag type and the immediates are integers of that width: the function reads, its parameter is an `i8`.
#guard match enumRead (tableBody "(0.enumtag(@e3) block1) (1.enumtag(@e3) block2) (2.enumtag(@e3) block3)") with
  | .ok m => (m.func? "f").map (·.params) == some [(0, .int 8)] &&
      (m.func? "f").map (·.blocks.head!.term) ==
        some (.base (.brTable (.var 0) none [(.imm 8 0, 1), (.imm 8 1, 2), (.imm 8 2, 3)]))
  | .error _ => false
#guard (enumRead (tableBody "block3 (0.enumtag(@e3) block1)")).toOption.isSome
#guard (enumRead (tableBody "block3 (0.enumtag(@e3) block1) (1.enumtag(@e3) block2)")).toOption.isSome
-- Without a default every variant needs an arm, once.
#guard hasSub (errOf (enumRead (tableBody "(0.enumtag(@e3) block1) (1.enumtag(@e3) block2)")))
  "without a default must have one arm for each variant"
#guard hasSub (errOf (enumRead (tableBody "(0.enumtag(@e3) block1) (0.enumtag(@e3) block2) (2.enumtag(@e3) block3)")))
  "without a default must have one arm for each variant"
#guard hasSub (errOf (enumRead (tableBody "(0.enumtag(@e3) block1) (1.enumtag(@e3) block2) (2.enumtag(@e3) block3) (3.enumtag(@e3) block1)")))
  "without a default must have one arm for each variant"
#guard hasSub (errOf (enumRead (tableBody "(0.enumtag(@e2) block1) (1.enumtag(@e3) block2) (2.enumtag(@e3) block3)")))
  "without a default must have one arm for each variant"
-- An immediate scrutinee is no arm (Sonatina's module optimizer leaves such tables between passes): read, and
-- refused for an arm missing (the scrutinee's tag, here), an arm twice, or arms of another enum.
#guard match enumRead (tableBody "(1.enumtag(@e2) block1) (0.enumtag(@e2) block2)" (scrut := "1.enumtag(@e2)")) with
  | .ok m => (m.func? "f").map (·.blocks.head!.term) ==
      some (.base (.brTable (.imm 1 1) none [(.imm 1 1, 1), (.imm 1 0, 2)]))
  | .error _ => false
#guard (enumRead (tableBody "(0.enumtag(@e3) block1) (2.enumtag(@e3) block3) (1.enumtag(@e3) block2)" (scrut := "2.enumtag(@e3)"))).toOption.isSome
#guard hasSub (errOf (enumRead (tableBody "(0.enumtag(@e2) block2)" (scrut := "1.enumtag(@e2)"))))
  "without a default must have one arm for each variant"
#guard hasSub (errOf (enumRead (tableBody "(0.enumtag(@e3) block1) (1.enumtag(@e3) block2)" (scrut := "2.enumtag(@e3)"))))
  "without a default must have one arm for each variant"
#guard hasSub (errOf (enumRead (tableBody "(1.enumtag(@e2) block1) (0.enumtag(@e2) block2) (1.enumtag(@e2) block3)" (scrut := "1.enumtag(@e2)"))))
  "without a default must have one arm for each variant"
#guard hasSub (errOf (enumRead (tableBody "(0.enumtag(@e2) block1) (1.enumtag(@e3) block2) (2.enumtag(@e3) block3)" (scrut := "0.enumtag(@e2)"))))
  "without a default must have one arm for each variant"
#guard hasSub (errOf (enumRead (tableBody "(0.enumtag(@e3) block1) (1.enumtag(@e3) block2) (2.enumtag(@e3) block3)" (scrut := "0.enumtag(@e2)"))))
  "without a default must have one arm for each variant"
-- A tag of an enum the text does not declare, a variant twice, an enum with no variant, a payload naming nothing.
#guard hasSub (errOf (Parse.parseModule (modText enumDecls [enumFn "v0.enumtag(@nope)" "        evm_stop;\n"])))
  "is not declared"
#guard hasSub (errOf (Parse.parseModule (modText [tgt, "type @d = enum {", "    #a,", "    #a,", "};"] [fn "f"])))
  "a variant twice"
#guard hasSub (errOf (Parse.parseModule (modText [tgt, "type @d = enum {", "};"] [fn "f"]))) "has no variant"
#guard hasSub (errOf (Parse.parseSectionModule (modText [tgt, "type @d = enum {", "    #a(@q),", "};"] [fn "f"])))
  "which the text does not declare"
-- A function names an enum, a struct holds one: read; `wfH` rejects the function (`aggregateValue`: an enum
-- is no value type), and accepts the declarations of enums nothing names.
#guard (Parse.parseSectionModule (modText enumDecls [enumFn "v0.@e3, v1.@w" "        evm_stop;\n"])).toOption.isSome
-- A global of an enum type has no initializer (Sonatina's initializers hold no enums).
#guard hasSub (errOf (Parse.parseSectionModule (modText [tgt, "type @d = enum {", "    #a,", "};", "global private const @d $g = 0;"] [fn "f"])))
  "is not of its type"
#guard reasons (modText enumDecls [fn "main"]) == []
#guard reasons (modText enumDecls [fn "main", enumFn "v0.@e3" "        evm_stop;\n"]) == ["aggregateValue"]
#guard reasons (modText enumDecls [fn "main", enumFn "v0.@w" "        evm_stop;\n"]) == ["aggregateValue"]
-- Sizes follow the target layout: the tag's word and the largest variant's payload (shared words).
private def structsOf (m : String) : List (String × List Ty) :=
  ((Parse.parseModule (modText enumDecls [fn m])).toOption.map (·.structs)).getD []
#guard sizeOf (structsOf "f") sizeFuel (.enum "e3") == some (32 + 96)
#guard sizeOf (structsOf "f") sizeFuel (.enum "e2") == some 64
#guard sizeOf (structsOf "f") sizeFuel (.struct "w") == some (32 + 96 + 32)
#guard sizeOf (structsOf "f") sizeFuel (.array (.enum "e2") 3) == some 192
#guard sizeOf (structsOf "f") sizeFuel (.struct "e3#1") == some 96
-- An enum is no struct for a field path (`gep`, `obj.proj`), and is an H type.
#guard (Ty.enum "e3").fieldTys (structsOf "f") == none && (Ty.struct "e3#1").fieldTys (structsOf "f") ==
  some [.int 8, .struct "p"]
#guard Ty.vType (structsOf "f") sizeFuel (.enum "e3") && Ty.vType (structsOf "f") sizeFuel (.struct "w")
#guard !Ty.hType (structsOf "f") sizeFuel (.enum "e3") && !Ty.hType (structsOf "f") sizeFuel (.struct "w") &&
  Ty.hType (structsOf "f") sizeFuel (.struct "p")
#guard !Ty.vType (structsOf "f") sizeFuel (.enum "nope")
#guard gepOffset (structsOf "f") (·.word fun _ => 0) (.ptr (.enum "e3")) [.int 256 0, .int 256 0] == none
-- A value is the tag and the fields of its variant only (V3): the tag must name a variant, at the tag's width,
-- and the fields must fit that variant.
#guard (Val.agg [.int 8 1, .agg [.int 8 5, .agg [.int 256 1, .int 256 2]]]).fitsIn (structsOf "f") (.enum "e3")
#guard (Val.agg [.int 8 0, .agg []]).fitsIn (structsOf "f") (.enum "e3")
#guard (Val.agg [.int 8 2, .agg []]).fitsIn (structsOf "f") (.enum "e3")
#guard !(Val.agg [.int 8 3, .agg []]).fitsIn (structsOf "f") (.enum "e3")
#guard !(Val.agg [.int 1 1, .agg [.int 8 5, .agg [.int 256 1, .int 256 2]]]).fitsIn (structsOf "f") (.enum "e3")
#guard !(Val.agg [.int 8 1, .agg [.int 8 5]]).fitsIn (structsOf "f") (.enum "e3")
#guard !(Val.agg [.int 8 0, .agg [.int 8 5]]).fitsIn (structsOf "f") (.enum "e3")
#guard !(Val.agg [.int 8 1, .agg [.int 8 256, .agg [.int 256 1, .int 256 2]]]).fitsIn (structsOf "f") (.enum "e3")
#guard !(Val.agg [.int 8 1]).fitsIn (structsOf "f") (.enum "e3")
#guard !(Val.agg []).fitsIn (structsOf "f") (.enum "e3")
#guard (Val.agg [.int 1 1, .agg [.int 256 9]]).fitsIn (structsOf "f") (.enum "e2")
#guard !(Val.agg [.int 8 1, .agg [.int 256 9]]).fitsIn (structsOf "f") (.enum "e2")
#guard (Val.agg [.agg [.int 8 2, .agg []], .int 256 4]).fitsIn (structsOf "f") (.struct "w")
-- No zero value: an enum is no type of raw memory, as `zero.T` of a type of memory needs.
#guard (Val.zeroOf (structsOf "f") sizeFuel (.enum "e3")).isNone

-- The table of a hand-built module: only `enumDecl` writes an enum, and what is no enum is no enum, whatever its
-- name or fields: `Ty.enum n` is then a type with no value, no size and no fields, every use of it stuck.
private def tabOf (vs : List (List Ty)) : List (String × List Ty) :=
  enumDecl "E" (vs.zipIdx.map fun (tys, i) => (s!"v{i}", tys))
private def noEnum (tab : List (String × List Ty)) : Bool :=
  (enumEntry tab "E").isNone && sizeOf tab sizeFuel (.enum "E") == none &&
    (Ty.enum "E").fieldTys tab == none && !Ty.vType tab sizeFuel (.enum "E") &&
    !(Val.agg [.int 1 0, .agg []]).fitsIn tab (.enum "E") && !(Val.agg []).fitsIn tab (.enum "E")
#guard tabOf [[], [.int 256]] == [("E", [.int 1, .struct "E#0", .struct "E#1"]),
  ("E#names", [.struct "v0", .struct "v1"]), ("E#0", []), ("E#1", [.int 256])]
#guard enumEntry (tabOf [[], [.int 256]]) "E" == some (1, [.struct "E#0", .struct "E#1"])
#guard !noEnum (tabOf [[], [.int 256]]) && (Val.agg [.int 1 1, .agg [.int 256 7]]).fitsIn (tabOf [[], [.int 256]]) (.enum "E")
-- a plain struct, a name nothing declares, no variant, a variant with no entry, a stray field, the wrong tag
-- width, the variants out of order
#guard noEnum [("E", [.int 256])] && noEnum [] && noEnum [("E", [.int 1])]
#guard noEnum [("E", [.int 1, .struct "E#0"])]
#guard noEnum [("E", [.int 1, .struct "E#0"]), ("E#0", [])]
#guard noEnum [("E", [.int 1, .struct "E#0"]), ("E#names", []), ("E#0", [])]
#guard noEnum [("E", [.int 1, .struct "E#0", .int 5]), ("E#names", [.struct "a", .struct "b"]), ("E#0", [])]
#guard noEnum [("E", [.int 8, .struct "E#0"]), ("E#names", [.struct "a"]), ("E#0", [])]
#guard noEnum [("E", [.int 1, .struct "E#1", .struct "E#0"]), ("E#names", [.struct "a", .struct "b"]),
  ("E#0", []), ("E#1", [])]
#guard noEnum [("E", [.int 1, .struct "F#0"]), ("E#names", [.struct "a"]), ("F#0", [])]
-- A struct named like the enum, or a variant (`E#0`), is a plain struct: the fields the entry lists, and the
-- size of a struct (the sum, where the enum's is the largest variant's).  No text names one (`#` is no character
-- of a name), and the reader reads `@E` of an enum as `Ty.enum`, in each place a type is written.
#guard (Ty.struct "E").fieldTys (tabOf [[.int 256], [.int 256]]) == some [.int 1, .struct "E#0", .struct "E#1"]
#guard sizeOf (tabOf [[.int 256], [.int 256]]) sizeFuel (.struct "E") == some 96 &&
  sizeOf (tabOf [[.int 256], [.int 256]]) sizeFuel (.enum "E") == some 64
#guard (Ty.struct "E#0").fieldTys (tabOf [[.int 256], [.int 256]]) == some [.int 256]
private def paramTys (hdr : String) : Option (List Ty) :=
  ((Parse.parseSectionModule (modText enumDecls [enumFn hdr "        evm_stop;\n"])).toOption.bind (·.funcs.head?)).map
    (·.params.map (·.2))
#guard paramTys "v0.@e3, v1.*@e3, v2.[@e3; 2], v3.objref<@e3>, v4.@w, v5.*@p" ==
  some [.enum "e3", .ptr (.enum "e3"), .array (.enum "e3") 2, .objRef (.enum "e3"), .struct "w", .ptr (.struct "p")]
#guard (paramTys "v0.@e3#1").isNone
#guard (paramTys "v0.*@e3#0").isNone
#guard (paramTys "v0.@e3x").isNone


/-! ### The value instructions of enums (E2)

`enum.make`, `enum.tag`, `enum.is_variant`, `enum.assert_variant` and `enum.extract` on a value
`[tag, fields of the variant]`: `assert_variant` and `extract` of another variant are `ub` (U4c), a
default-less `br_table` that matches no arm is `ub`, and `wfH` rejects each instruction (`enum`). -/

def enumMod (body : String) : String := modText enumDecls [prog body]
def enumOut (o : Oracle) (body : String) : String := outcome o (enumMod body)
def enumStuck (body : String) : Bool := (errOf (Parse.parseModule (enumMod body))).isNone && isStuck (enumOut apart body)

#guard enumOut apart ("        v1.@e2 = enum.make @e2 #b 7.i256;\n        v2.i256 = enum.extract v1 #b 0.i256;\n" ++ ret1 "v2") == "return [7]"
-- fields of a variant: a narrow integer and a struct, the struct as `zero.@p`
#guard enumOut apart ("        v1.@e3 = enum.make @e3 #y 5.i8 zero.@p;\n        v2.i8 = enum.extract v1 #y 0.i256;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [5]"
#guard enumOut apart ("        v1.@e3 = enum.make @e3 #y 5.i8 zero.@p;\n        v2.@p = enum.extract v1 #y 1.i256;\n        v3.i256 = extract_value v2 1.i256;\n" ++ ret1 "v3") == "return [0]"
-- the tag: an integer of the tag's width, `i1` for two variants and `i8` for three
#guard enumOut apart ("        v1.@e3 = enum.make @e3 #z;\n        v2.enumtag(@e3) = enum.tag v1;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [2]"
#guard enumOut apart ("        v1.@e2 = enum.make @e2 #b 7.i256;\n        v2.enumtag(@e2) = enum.tag v1;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [1]"
#guard enumOut apart ("        v1.@e3 = enum.make @e3 #y 5.i8 zero.@p;\n        v2.i1 = enum.is_variant v1 #y;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [1]"
#guard enumOut apart ("        v1.@e3 = enum.make @e3 #y 5.i8 zero.@p;\n        v2.i1 = enum.is_variant v1 #x;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [0]"
#guard enumOut apart ("        v1.@e2 = enum.make @e2 #a;\n        v2.i1 = enum.is_variant v1 #a;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") == "return [1]"
-- a variant that is not the active one: `ub` (U4c), at an assertion and at an extraction
#guard enumOut apart "        v1.@e3 = enum.make @e3 #x;\n        enum.assert_variant v1 #x;\n        evm_stop;\n" == "return []"
#guard enumOut apart "        v1.@e3 = enum.make @e3 #x;\n        enum.assert_variant v1 #y;\n        evm_stop;\n" == "ub"
#guard enumOut apart "        v1.@e2 = enum.make @e2 #a;\n        v2.i256 = enum.extract v1 #b 0.i256;\n        evm_stop;\n" == "ub"
-- an index past the active variant's fields, a make of fields that do not fit, a value that is no enum
#guard enumStuck "        v1.@e2 = enum.make @e2 #b 7.i256;\n        v2.i256 = enum.extract v1 #b 1.i256;\n        evm_stop;\n"
#guard enumStuck "        v1.@e2 = enum.make @e2 #b 7.i8;\n        evm_stop;\n"
#guard enumStuck "        v1.@e2 = enum.make @e2 #b;\n        evm_stop;\n"
#guard enumStuck "        v1.@e2 = enum.make @e2 #a 7.i256;\n        evm_stop;\n"
-- the reader: a variant the enum does not have, a variant of another enum, an operand that is no enum, a type
-- that is no enum, a bad index
private def enumErr (body : String) : Bool := (errOf (Parse.parseModule (enumMod body))).isSome
#guard enumErr "        v1.@e2 = enum.make @e2 #nope;\n        evm_stop;\n"
#guard enumErr "        v1.@e2 = enum.make @e2 #x;\n        evm_stop;\n"
#guard enumErr "        v1.@p = enum.make @p #x;\n        evm_stop;\n"
#guard enumErr "        v1.@e2 = enum.make @e2 #b 7.i256;\n        v2.i256 = enum.extract v1 #y 0.i256;\n        evm_stop;\n"
#guard enumErr "        v1.@e2 = enum.make @e2 #b 7.i256;\n        v2.i256 = enum.extract v1 #b v1;\n        evm_stop;\n"
#guard enumErr "        v1.*i256 = alloca i256;\n        enum.assert_variant v1 #a;\n        evm_stop;\n"
#guard enumErr "        v1.@e2 = enum.make @e2 #b 7.i256;\n        enum.assert_variant 1.i256 #b;\n        evm_stop;\n"
-- `wfH` rejects each of them (`enum`), and a value of an enum is no value type
#guard reasons (enumMod "        v1.@e2 = enum.make @e2 #b 7.i256;\n        evm_stop;\n") == ["aggregateValue", "enum"]
#guard reasons (enumMod "        v1.@e2 = enum.make @e2 #b 7.i256;\n        v2.i256 = enum.extract v1 #b 0.i256;\n        v3.enumtag(@e2) = enum.tag v1;\n        v4.i1 = enum.is_variant v1 #a;\n        enum.assert_variant v1 #b;\n        evm_stop;\n") ==
  ["aggregateValue", "enum", "enum", "enum", "enum", "enum"]
-- A default-less `br_table` that matches no arm is `ub` (Sonatina: control_flow.rs), where it was stuck: the
-- lowering promotes the last arm to the default.  A table that matches an arm goes there.
private def tableMod (scrut : String) : String :=
  enumMod s!"        br_table {scrut} (0.i8 block1) (1.i8 block2);\n    block1:\n        evm_stop;\n    block2:\n        evm_revert 0.i256 0.i256;\n"
#guard outcome apart (tableMod "0.i8") == "return []"
#guard outcome apart (tableMod "1.i8") == "revert []"
#guard outcome apart (tableMod "2.i8") == "ub"
-- A table over an immediate tag goes to the arm of that tag.
private def immTableMod (scrut : String) : String :=
  enumMod s!"        br_table {scrut} (1.enumtag(@e2) block1) (0.enumtag(@e2) block2);\n    block1:\n        evm_stop;\n    block2:\n        evm_revert 0.i256 0.i256;\n"
#guard outcome apart (immTableMod "1.enumtag(@e2)") == "return []"
#guard outcome apart (immTableMod "0.enumtag(@e2)") == "revert []"
-- A snapshot of a function that names an enum is read with the table of its text (`parseSnapshot`): the tag's
-- width, `@E` and the names of the variants.
private def snapFn (body : String) : String := s!"func private %g(v0.@e3) \{\n    block0:\n{body}}\n"
private def snapTab : List (String × List Ty) :=
  (Parse.parseModule (modText enumDecls [fn "f"])).toOption.map (·.structs) |>.getD []
#guard (Parse.parseSnapshot (snapFn "        v1.enumtag(@e3) = enum.tag v0;\n        v2.i256 = enum.extract v0 #y 0.i256;\n        evm_stop;\n") snapTab).toOption.isSome
#guard (Parse.parseSnapshot (snapFn "        v1.enumtag(@e3) = enum.tag v0;\n        evm_stop;\n")).toOption.isNone
#guard (Parse.parseSnapshot (snapFn "        v1.i1 = enum.is_variant v0 #nope;\n        evm_stop;\n") snapTab).toOption.isNone
-- Dead declarations (review 86, item 7): an enum whose payload has an `objref` or a narrow integer, and a
-- struct that names an enum, are read, kept in the table, and rejected by nothing while no function names them.
private def deadMod : String :=
  modText [tgt, "type @d = enum {", "    #a(objref<i8>),", "    #b(i8, i1),", "};", "type @s = {@d, @d};"] [fn "main"]
#guard (Parse.parseSectionModule deadMod).toOption.isSome
#guard (Parse.parseSectionModule deadMod).toOption.map (fun m => (enumEntry m.structs "d").isSome) == some true
#guard reasons deadMod == []


/-! ### Enums in objects (E3a): `enum.get_tag`, `enum.assert_variant_ref`, `enum.proj`

The object `v1 : objref<@e2>` and a raw store through its storage `v2` write the tag word.  `get_tag` and
`assert_variant_ref` are `ub` for an unwritten tag, a tag that is no variant and (`assert_variant_ref`) another
variant; `proj` is the offset of the field in the object (`32` for the first field of `#b`), with no check of the
tag, as `obj.proj`. -/

private def objE (tag body : String) : String :=
  "        v1.objref<@e2> = obj.alloc @e2;\n        v2.*@e2 = obj.materialize.stack v1;\n" ++
    (if tag == "" then "" else s!"        mstore v2 {tag} i256;\n") ++ body

#guard enumOut apart (objE "1.i256" ("        v3.enumtag(@e2) = enum.get_tag v1;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4")) == "return [1]"
#guard enumOut apart (objE "0.i256" ("        v3.enumtag(@e2) = enum.get_tag v1;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4")) == "return [0]"
-- an unwritten tag, a tag word that is no variant, a tag word with a bit above the tag's width
#guard enumOut apart (objE "" "        v3.enumtag(@e2) = enum.get_tag v1;\n        evm_stop;\n") == "ub"
#guard enumOut apart (objE "2.i256" "        v3.enumtag(@e2) = enum.get_tag v1;\n        evm_stop;\n") == "ub"
#guard enumOut apart (objE "256.i256" "        v3.enumtag(@e2) = enum.get_tag v1;\n        evm_stop;\n") == "ub"
-- the same reference back when the tag is the variant's; `ub` for another variant, an unwritten tag
#guard enumOut apart (objE "1.i256" ("        v3.objref<@e2> = enum.assert_variant_ref v1 #b;\n        v4.*@e2 = obj.materialize.stack v3;\n        v5.i1 = eq v4 v2;\n        v6.i256 = zext v5 i256;\n" ++ ret1 "v6")) == "return [1]"
#guard enumOut apart (objE "1.i256" "        v3.objref<@e2> = enum.assert_variant_ref v1 #a;\n        evm_stop;\n") == "ub"
#guard enumOut apart (objE "" "        v3.objref<@e2> = enum.assert_variant_ref v1 #a;\n        evm_stop;\n") == "ub"
#guard enumErr "        v1.objref<@p> = obj.alloc @p;\n        v3.enumtag(@e2) = enum.get_tag v1;\n        evm_stop;\n"
#guard enumErr "        v1.i256 = add 1.i256 1.i256;\n        v3.enumtag(@e2) = enum.get_tag v1;\n        evm_stop;\n"
#guard enumOut apart (objE "" ("        v3.objref<i256> = enum.proj v1 #b 0.i256;\n        v4.*i256 = obj.materialize.stack v3;\n        v5.i256 = ptr_to_int v4 i256;\n        v6.i256 = ptr_to_int v2 i256;\n        v7.i256 = sub v5 v6;\n" ++ ret1 "v7")) == "return [32]"
#guard enumOut apart (objE "1.i256" ("        v3.objref<i256> = enum.proj v1 #b 0.i256;\n        v4.*i256 = obj.materialize.stack v3;\n        mstore v4 7.i256 i256;\n        v5.i256 = ptr_to_int v2 i256;\n        v6.i256 = add v5 32.i256;\n        v7.*i256 = int_to_ptr v6 *i256;\n        v8.i256 = mload v7 i256;\n" ++ ret1 "v8")) == "return [7]"
-- a field that does not exist, a variant that does not exist, an object that is no enum's, an operand that is no object
#guard enumStuck (objE "" "        v3.objref<i256> = enum.proj v1 #a 0.i256;\n        evm_stop;\n")
#guard enumErr (objE "" "        v3.objref<i256> = enum.proj v1 #y 0.i256;\n        evm_stop;\n")
#guard enumErr "        v1.objref<@p> = obj.alloc @p;\n        v3.objref<i256> = enum.proj v1 #a 0.i256;\n        evm_stop;\n"
#guard enumErr "        v1.i256 = add 1.i256 1.i256;\n        v3.objref<i256> = enum.proj v1 #a 0.i256;\n        evm_stop;\n"

/-! ## Constant references (`const.ref`, `const.proj`, `const.index`, `const.load`; review 91 §1.1)

A `constref<T>` is a path into a global's initializer: it has no address and no storage, so no
scalar instruction takes it (they are stuck on it, as on an aggregate).  `const.ref` names a global of
the module at its declared type; `const.proj` and `const.index` extend the path (`const.index` does
not look at the length: Sonatina's verifier checks only an immediate index, and the instruction
may be hoisted above a bounds check); `const.load` follows it and is `ub` at the first array index
at or past the length (Sonatina's `may_fault` has `const.load` fault out of bounds). -/

/-- A module with constant globals and one function that runs `body`, and the other functions. -/
def cModF (body : String) (fs : List String) : String :=
  modText [tgt, "type @p = {i64, i256};", "type @q = {@p, i8};", "type @e = {};",
    "global private const [i64; 3] $a = [10, 20, 30];",
    "global private const [[i256; 2]; 2] $m = [[1, 2], [3, 4]];",
    "global private const @p $s = {7, 8};",
    "global private const @q $t = {{9, 10}, -2};",
    "global private const [i8; 2] $sg = [-1, 127];",
    "global private const [i1; 2] $b = [1, 0];",
    "global private const [i256; 1] $n = [-1];",
    "global private const [@p; 2] $ps = [{1, 2}, {3, 4}];"]
    (prog body :: fs)

def cMod (body : String) : String := cModF body []

def cOut (o : Oracle) (body : String) : String := outcomeOf true o (hobj (cMod body))

def cErr (body : String) : Option String := errOf (Parse.parseModule (cMod body))

/-- The section reader's error, which checks the globals `const.ref` names. -/
def cSecErr (body : String) : Option String := errOf (Parse.parseSectionModule (cMod body))

-- Reading: the type of each reference operand is its declared pointee.
#guard (cErr "        v1.constref<[i64; 3]> = const.ref $a;\n        evm_stop;\n").isNone
#guard (cErr "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.constref<i64> = const.index v1 1.i256;\n        v3.i64 = const.load v2;\n        evm_stop;\n").isNone
#guard (cErr "        v1.constref<@p> = const.ref $s;\n        v2.constref<i256> = const.proj v1 1.i256;\n        evm_stop;\n").isNone
-- A load of a leaf, by `const.index` and by `const.proj`.
#guard cOut apart ("        v1.constref<[i64; 3]> = const.ref $a;\n        v2.constref<i64> = const.index v1 1.i256;\n        v3.i64 = const.load v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4") == "return [20]"
#guard cOut same ("        v1.constref<[i64; 3]> = const.ref $a;\n        v2.constref<i64> = const.index v1 1.i256;\n        v3.i64 = const.load v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4") == "return [20]"
#guard cOut apart ("        v1.constref<@p> = const.ref $s;\n        v2.constref<i256> = const.proj v1 1.i256;\n        v3.i256 = const.load v2;\n" ++ ret1 "v3") == "return [8]"
#guard cOut apart ("        v1.constref<@p> = const.ref $s;\n        v2.constref<i64> = const.proj v1 0.i256;\n        v3.i64 = const.load v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4") == "return [7]"
-- A path of two fields in one step or in two; an array of arrays by two indices.
#guard cOut apart ("        v1.constref<@q> = const.ref $t;\n        v2.constref<i256> = const.proj v1 0.i256 1.i256;\n        v3.i256 = const.load v2;\n" ++ ret1 "v3") == "return [10]"
#guard cOut apart ("        v1.constref<@q> = const.ref $t;\n        v2.constref<@p> = const.proj v1 0.i256;\n        v3.constref<i256> = const.proj v2 1.i256;\n        v4.i256 = const.load v3;\n" ++ ret1 "v4") == "return [10]"
#guard cOut apart ("        v1.constref<[[i256; 2]; 2]> = const.ref $m;\n        v2.constref<[i256; 2]> = const.index v1 1.i256;\n        v3.constref<i256> = const.index v2 0.i256;\n        v4.i256 = const.load v3;\n" ++ ret1 "v4") == "return [3]"
-- A load of an aggregate leaf is the aggregate of its leaves.
#guard cOut apart ("        v1.constref<[[i256; 2]; 2]> = const.ref $m;\n        v2.constref<[i256; 2]> = const.index v1 1.i256;\n        v3.[i256; 2] = const.load v2;\n        v4.i256 = extract_value v3 1.i256;\n" ++ ret1 "v4") == "return [4]"
#guard cOut apart ("        v1.constref<@p> = const.ref $s;\n        v2.@p = const.load v1;\n        v3.i256 = extract_value v2 1.i256;\n" ++ ret1 "v3") == "return [8]"
#guard cOut apart ("        v1.constref<[@p; 2]> = const.ref $ps;\n        v2.[@p; 2] = const.load v1;\n        v3.@p = extract_value v2 1.i256;\n        v4.i256 = extract_value v3 1.i256;\n" ++ ret1 "v4") == "return [4]"
-- A signed leaf is its two's complement at its width; `i1` leaves are `i1`.
#guard cOut apart ("        v1.constref<[i8; 2]> = const.ref $sg;\n        v2.constref<i8> = const.index v1 0.i256;\n        v3.i8 = const.load v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4") == "return [255]"
#guard cOut apart ("        v1.constref<[i8; 2]> = const.ref $sg;\n        v2.constref<i8> = const.index v1 0.i256;\n        v3.i8 = const.load v2;\n        v4.i256 = sext v3 i256;\n        v5.i256 = and v4 255.i256;\n" ++ ret1 "v5") == "return [255]"
#guard cOut apart ("        v1.constref<[i8; 2]> = const.ref $sg;\n        v2.constref<i8> = const.index v1 1.i256;\n        v3.i8 = const.load v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4") == "return [127]"
#guard cOut apart ("        v1.constref<@q> = const.ref $t;\n        v2.constref<i8> = const.proj v1 1.i256;\n        v3.i8 = const.load v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4") == "return [254]"
#guard cOut apart ("        v1.constref<[i256; 1]> = const.ref $n;\n        v2.constref<i256> = const.index v1 0.i256;\n        v3.i256 = const.load v2;\n        v4.i256 = and v3 255.i256;\n" ++ ret1 "v4") == "return [255]"
#guard cOut apart ("        v1.constref<[i1; 2]> = const.ref $b;\n        v2.constref<i1> = const.index v1 0.i256;\n        v3.i1 = const.load v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4") == "return [1]"
#guard cOut apart ("        v1.constref<[i1; 2]> = const.ref $b;\n        v2.constref<i1> = const.index v1 1.i256;\n        v3.i1 = const.load v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4") == "return [0]"
-- `const.index` past the end is lazy: forming the reference, and projecting it, is not `ub`; `const.load`
-- of it, or of a reference projected from it, is (an index at or past the length, a negative one, a
-- huge one, a variable one, in an inner array).
#guard cOut apart "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.constref<i64> = const.index v1 3.i256;\n        evm_stop;\n" == "return []"
#guard cOut apart "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.constref<i64> = const.index v1 3.i256;\n        v3.i64 = const.load v2;\n        evm_stop;\n" == "ub"
#guard cOut apart "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.constref<i64> = const.index v1 -1.i256;\n        v3.i64 = const.load v2;\n        evm_stop;\n" == "ub"
#guard cOut apart "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.constref<i64> = const.index v1 18446744073709551616.i256;\n        v3.i64 = const.load v2;\n        evm_stop;\n" == "ub"
#guard cOut apart ("        v1.constref<[i64; 3]> = const.ref $a;\n        v2.constref<i64> = const.index v1 2.i256;\n        v3.i64 = const.load v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4") == "return [30]"
#guard cOut apart "        v1.constref<[i64; 3]> = const.ref $a;\n        v0.i64 = add 1.i64 2.i64;\n        v2.constref<i64> = const.index v1 v0;\n        v3.i64 = const.load v2;\n        evm_stop;\n" == "ub"
#guard cOut apart ("        v1.constref<[i64; 3]> = const.ref $a;\n        v0.i64 = add 1.i64 1.i64;\n        v2.constref<i64> = const.index v1 v0;\n        v3.i64 = const.load v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4") == "return [30]"
#guard cOut apart "        v1.constref<[@p; 2]> = const.ref $ps;\n        v2.constref<@p> = const.index v1 2.i256;\n        v3.constref<i256> = const.proj v2 1.i256;\n        evm_stop;\n" == "return []"
#guard cOut apart "        v1.constref<[@p; 2]> = const.ref $ps;\n        v2.constref<@p> = const.index v1 2.i256;\n        v3.constref<i256> = const.proj v2 1.i256;\n        v4.i256 = const.load v3;\n        evm_stop;\n" == "ub"
#guard cOut apart "        v1.constref<[@p; 2]> = const.ref $ps;\n        v2.constref<@p> = const.index v1 2.i256;\n        v3.@p = const.load v2;\n        evm_stop;\n" == "ub"
#guard cOut apart "        v1.constref<[[i256; 2]; 2]> = const.ref $m;\n        v2.constref<[i256; 2]> = const.index v1 1.i256;\n        v3.constref<i256> = const.index v2 2.i256;\n        evm_stop;\n" == "return []"
#guard cOut apart "        v1.constref<[[i256; 2]; 2]> = const.ref $m;\n        v2.constref<[i256; 2]> = const.index v1 1.i256;\n        v3.constref<i256> = const.index v2 2.i256;\n        v4.i256 = const.load v3;\n        evm_stop;\n" == "ub"
#guard cOut apart "        v1.constref<[[i256; 2]; 2]> = const.ref $m;\n        v2.constref<[i256; 2]> = const.index v1 2.i256;\n        v3.constref<i256> = const.index v2 0.i256;\n        v4.i256 = const.load v3;\n        evm_stop;\n" == "ub"
-- A reference is a value like another: a parameter, an argument, a result, a `phi`; one global can be
-- named twice.
def cCallee : String :=
  "func private %f(v0.constref<[i64; 3]>) -> i64 {\n    block0:\n        v2.constref<i64> = const.index v0 2.i256;\n        v3.i64 = const.load v2;\n        return v3;\n}\n"
#guard outcomeOf true apart (hobj (cModF ("        v1.constref<[i64; 3]> = const.ref $a;\n        v2.i64 = call %f v1;\n        v3.i256 = zext v2 i256;\n" ++ ret1 "v3") [cCallee])) == "return [30]"
def cRet : String :=
  "func private %g() -> constref<[i64; 3]> {\n    block0:\n        v1.constref<[i64; 3]> = const.ref $a;\n        return v1;\n}\n"
#guard outcomeOf true apart (hobj (cModF ("        v1.constref<[i64; 3]> = call %g;\n        v2.constref<i64> = const.index v1 0.i256;\n        v3.i64 = const.load v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4") [cRet])) == "return [10]"
#guard outcomeOf true apart (hobj (cModF ("        v1.constref<[i64; 3]> = const.ref $a;\n        jump block1;\n    block1:\n        v2.constref<[i64; 3]> = phi (v1 block0);\n        v3.constref<i64> = const.index v2 1.i256;\n        v4.i64 = const.load v3;\n        v5.i256 = zext v4 i256;\n" ++ ret1 "v5") [])) == "return [20]"
-- A reference passed where an integer is declared is stuck where it is bound: an integer parameter, a
-- result declared at an integer.
#guard isStuck (outcomeOf true apart (hobj (cModF "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.i64 = call %h v1;\n        evm_stop;\n"
  ["func private %h(v0.i256) -> i64 {\n    block0:\n        return 0.i64;\n}\n"])))
#guard isStuck (outcomeOf true apart (hobj (cModF "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.i256 = call %g;\n        evm_stop;\n" [cRet])))
-- A reference has the type it was made at and fits no other `constref<_>` (Sonatina's verifier types
-- every one): a result, an argument, a `phi` or a declared result of an instruction at another pointee is
-- stuck where it is bound.
#guard isStuck (outcomeOf true apart (hobj (cModF "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.constref<@p> = call %g;\n        evm_stop;\n" [cRet])))
#guard isStuck (outcomeOf true apart (hobj (cModF "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.i64 = call %k v1;\n        evm_stop;\n"
  ["func private %k(v0.constref<i8>) -> i64 {\n    block0:\n        return 0.i64;\n}\n"])))
#guard isStuck (outcomeOf true apart (hobj (cModF "        v1.constref<[i64; 3]> = const.ref $a;\n        jump block1;\n    block1:\n        v2.constref<i8> = phi (v1 block0);\n        evm_stop;\n" [])))
#guard isStuck (cOut apart "        v1.constref<@p> = const.ref $s;\n        v2.constref<i64> = const.proj v1 1.i256;\n        evm_stop;\n")
#guard isStuck (cOut apart "        v1.constref<[@p; 2]> = const.ref $ps;\n        v2.constref<@q> = const.index v1 0.i256;\n        evm_stop;\n")
#guard isStuck (cOut apart "        v1.constref<[@p; 2]> = const.ref $ps;\n        v2.constref<@p> = const.index v1 5.i256;\n        v3.constref<@q> = const.proj v2 0.i256;\n        evm_stop;\n")
-- A projection at a type other than the reference's is stuck, and so is a declared result that is not
-- the field's.
#guard isStuck (cOut apart "        v1.constref<@p> = const.ref $s;\n        v2.constref<@q> = const.proj v1 0.i256;\n        evm_stop;\n")
-- A load of a reference at a type that is not the leaf's is stuck (the leaf is an array, bound to `i64`).
#guard isStuck (cOut apart "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.i64 = const.load v1;\n        evm_stop;\n")
-- `const.proj` of an array and `const.index` of a struct are stuck, as is a field that is not there, and
-- a reference or an aggregate as an index.
#guard isStuck (cOut apart "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.constref<i64> = const.proj v1 0.i256;\n        evm_stop;\n")
#guard isStuck (cOut apart "        v1.constref<@p> = const.ref $s;\n        v2.constref<i64> = const.index v1 0.i256;\n        evm_stop;\n")
#guard isStuck (cOut apart "        v1.constref<@p> = const.ref $s;\n        v2.constref<i64> = const.proj v1 2.i256;\n        evm_stop;\n")
#guard isStuck (cOut apart "        v1.constref<@p> = const.ref $s;\n        v2.constref<i64> = const.proj v1 v1;\n        evm_stop;\n")
#guard isStuck (cOut apart "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.constref<i64> = const.index v1 v1;\n        evm_stop;\n")
-- Every instruction other than the four is stuck on a reference: a scalar one (as on an aggregate), a
-- memory access, a conversion, an aggregate, a terminator.
def cStuck (inst : String) : Bool :=
  (cErr s!"        v1.constref<[i64; 3]> = const.ref $a;\n        {inst}\n        evm_stop;\n").isNone &&
    isStuck (cOut apart s!"        v1.constref<[i64; 3]> = const.ref $a;\n        {inst}\n        evm_stop;\n")
#guard cStuck "v2.i256 = add v1 1.i256;"
#guard cStuck "v2.i256 = add 1.i256 v1;"
#guard cStuck "v2.i256 = and v1 v1;"
#guard cStuck "v2.i1 = eq v1 v1;"
#guard cStuck "v2.i1 = is_zero v1;"
#guard cStuck "v2.i256 = not v1;"
#guard cStuck "v2.i256 = zext v1 i256;"
#guard cStuck "v2.i256 = sext v1 i256;"
#guard cStuck "v2.i64 = trunc v1 i64;"
#guard cStuck "v2.i256 = bitcast v1 i256;"
#guard cStuck "v2.i256 = ptr_to_int v1 i256;"
#guard cStuck "v2.*i256 = int_to_ptr v1 *i256;"
#guard cStuck "v2.i256 = select 1.i1 v1 v1;"
#guard cStuck "v2.i256 = mload v1 i256;"
#guard cStuck "mstore v1 1.i256 i256;"
#guard cStuck "v2.*i256 = alloca i256;\n        mstore v2 v1 i256;"
#guard cStuck "v2.*i256 = gep v1 0.i256;"
#guard cStuck "v2.i256 = evm_sload v1;"
#guard cStuck "evm_sstore 0.i256 v1;"
#guard cStuck "v2.i256 = evm_keccak256_words v1;"
#guard cStuck "v2.i256 = black_box v1;"
#guard cStuck "v2.i256 = extract_value v1 0.i256;"
#guard cStuck "v2.@p = agg.make @p v1 2.i256;"
#guard cStuck "v2.*i256 = evm_malloc v1;"
#guard cStuck "(v2.i256, v3.i1) = uaddo v1 1.i256;"
-- The terminators too (a reference stored nowhere, returned as data, or tested).
#guard isStuck (cOut apart "        v1.constref<[i64; 3]> = const.ref $a;\n        evm_return v1 1.i256;\n")
#guard isStuck (cOut apart "        v1.constref<[i64; 3]> = const.ref $a;\n        evm_revert 0.i256 v1;\n")
#guard isStuck (cOut apart "        v1.constref<[i64; 3]> = const.ref $a;\n        br v1 block0 block0;\n")
-- Reading: a global the module does not declare, one at another type, a result of another type, an
-- operand that is not a reference (an immediate, a value of another type, an undeclared one), an arity the
-- instruction does not have.
#guard hasSub (cSecErr "        v1.constref<[i64; 3]> = const.ref $nope;\n        evm_stop;\n") "is not a global of the module"
#guard hasSub (cSecErr "        v1.constref<i64> = const.ref $a;\n        evm_stop;\n") "declared at a type other than the global's"
#guard hasSub (cSecErr "        v1.i256 = const.ref $a;\n        evm_stop;\n") "must define one value of type constref<T>"
#guard hasSub (cErr "        v1.i256 = const.ref $a;\n        evm_stop;\n") "must define one value of type constref<T>"
#guard hasSub (cErr "        v2.i64 = const.load 1.i256;\n        evm_stop;\n") "immediate"
#guard hasSub (cErr "        v2.i64 = const.load v9;\n        evm_stop;\n") "undeclared"
#guard hasSub (cErr "        v1.objref<i256> = obj.alloc i256;\n        v2.i256 = const.load v1;\n        evm_stop;\n") "not declared as a constant reference"
#guard hasSub (cErr "        v1.constref<i256> = const.ref $n;\n        v2.i256 = obj.load v1;\n        evm_stop;\n") "not declared as an object reference"
#guard (cErr "        v1.constref<[i64; 3]> = const.ref $a $a;\n        evm_stop;\n").isSome
#guard (cErr "        v1.constref<[i64; 3]> = const.ref;\n        evm_stop;\n").isSome
#guard (cErr "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.constref<i64> = const.index v1;\n        evm_stop;\n").isSome
#guard (cErr "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.constref<i64> = const.index v1 1.i256 2.i256;\n        evm_stop;\n").isSome
#guard (cErr "        v1.constref<@p> = const.ref $s;\n        v2.constref<i64> = const.proj v1;\n        evm_stop;\n").isSome
#guard (cErr "        v1.constref<[i64; 3]> = const.ref $a;\n        v2.i64 = const.load v1 v1;\n        evm_stop;\n").isSome
-- The machine IR's reader reads none of the four.
#guard (errOf (Fe.Sonatina.Parse.parseModule (cMod "        v1.constref<[i64; 3]> = const.ref $a;\n        evm_stop;\n"))).isSome
-- A `const.ref` of an unknown global, or of one at another type, is stuck where the semantics meets it
-- (a module the section reader would not read).
#guard isStuck (cOut apart "        v1.constref<[i64; 3]> = const.ref $nope;\n        evm_stop;\n")
#guard isStuck (cOut apart "        v1.constref<i64> = const.ref $a;\n        evm_stop;\n")
-- `wfH` leaves the instruction to the later passes, as it does an object one.
#guard (wfReasons (hobj (cMod "        v1.constref<[i64; 3]> = const.ref $a;\n        evm_stop;\n")).runtime).map (·.1) == ["aggregateValue", "const"]

-- `const.ref` names its global with the `$` sigil, as `sym_addr` does (review 92 H1).
#guard hasSub (cErr "        v1.constref<[i64; 3]> = const.ref a;\n        evm_stop;\n") "expected $name"
#guard hasSub (cErr "        v1.constref<[i64; 3]> = const.ref %a;\n        evm_stop;\n") "expected $name"
#guard hasSub (cErr "        v1.constref<[i64; 3]> = const.ref &a;\n        evm_stop;\n") "expected $name"
#guard hasSub (cErr "        v1.constref<[i64; 3]> = const.ref $;\n        evm_stop;\n") "expected $name"
#guard hasSub (cErr "        v1.constref<[i64; 3]> = const.ref $a-b;\n        evm_stop;\n") "expected $name"
-- `const.proj` takes non-negative integer indices (review 92 H2): a negative one and `1.i1` (all ones:
-- negative in Sonatina's verifier) are stuck, `0.i1` and a wide positive one are not; no index at all is
-- stuck (the reader does not read it, so the instruction is built).  The verifier asks for immediates;
-- H reads the value (below).
-- (a variable index is read by its value, not stuck as the verifier has it, so that a renaming of
-- operands keeps the meaning: `stepInst_mapOps`.)
#guard cOut apart ("        v1.constref<@p> = const.ref $s;\n        v0.i256 = add 0.i256 1.i256;\n        v2.constref<i256> = const.proj v1 v0;\n        v3.i256 = const.load v2;\n" ++ ret1 "v3") == "return [8]"
#guard isStuck (cOut apart "        v1.constref<@p> = const.ref $s;\n        v0.i1 = lt 1.i256 2.i256;\n        v2.constref<i256> = const.proj v1 v0;\n        evm_stop;\n")
#guard isStuck (cOut apart "        v1.constref<@p> = const.ref $s;\n        v0.i8 = add 255.i8 0.i8;\n        v2.constref<i256> = const.proj v1 v0;\n        evm_stop;\n")
#guard isStuck (cOut apart "        v1.constref<@p> = const.ref $s;\n        v2.constref<i256> = const.proj v1 1.i1;\n        evm_stop;\n")
#guard isStuck (cOut apart "        v1.constref<@p> = const.ref $s;\n        v2.constref<i64> = const.proj v1 -1.i8;\n        evm_stop;\n")
#guard isStuck (cOut apart "        v1.constref<@p> = const.ref $s;\n        v2.constref<i64> = const.proj v1 -1.i256;\n        evm_stop;\n")
#guard cOut apart ("        v1.constref<@p> = const.ref $s;\n        v2.constref<i64> = const.proj v1 0.i1;\n        v3.i64 = const.load v2;\n        v4.i256 = zext v3 i256;\n" ++ ret1 "v4") == "return [7]"
#guard cOut apart ("        v1.constref<@p> = const.ref $s;\n        v2.constref<i256> = const.proj v1 1.i8;\n        v3.i256 = const.load v2;\n" ++ ret1 "v3") == "return [8]"
/-- The module `cMod body` with `f` applied to every instruction. -/
def cObjWith (f : HInst → HInst) (body : String) : Object :=
  let m := (Parse.parseModule (cMod body)).toOption.getD default
  let m := { m with funcs := m.funcs.map fun fn => { fn with blocks := fn.blocks.map fun b =>
    { b with body := b.body.map fun s => { s with inst := f s.inst } } } }
  let s : HSection := ⟨m, "main", [(".", 0, 0)]⟩
  ⟨s, s⟩
def noIdx : HInst → HInst
  | .constProj ty b _ => .constProj ty b []
  | i => i
#guard isStuck (outcomeOf true apart (cObjWith noIdx "        v1.constref<@p> = const.ref $s;\n        v2.constref<@p> = const.proj v1 1.i256;\n        evm_stop;\n"))
#guard outcomeOf true apart (cObjWith id "        v1.constref<@p> = const.ref $s;\n        v2.constref<i256> = const.proj v1 1.i256;\n        evm_stop;\n") == "return []"
-- Constant data is an integer, an array or a struct of constant data, and only `const.ref` of a type of
-- constant data is a reference: a zero-length array of pointers, of `unit`, of `constref`, of an
-- undeclared struct is none, as in Sonatina's verifier (review 92 H3).
def cZMod (body : String) : String :=
  modText [tgt, "type @p = {i64, i256};",
    "global private const [*i8; 0] $z0 = [];", "global private const [unit; 0] $z1 = [];",
    "global private const [constref<i256>; 0] $z2 = [];", "global private const [@missing; 0] $z3 = [];",
    "global private const [i64; 0] $z4 = [];", "global private const [@p; 0] $z5 = [];",
    "global private const [[objref<i8>; 0]; 2] $z6 = [[], []];"]
    [prog body]
def cZOut (body : String) : String := outcomeOf true apart (hobj (cZMod body))
#guard (errOf (Parse.parseModule (cZMod "        evm_stop;\n"))).isNone
#guard cZOut "        v1.constref<[i64; 0]> = const.ref $z4;\n        v2.[i64; 0] = const.load v1;\n        evm_stop;\n" == "return []"
#guard cZOut "        v1.constref<[@p; 0]> = const.ref $z5;\n        v2.[@p; 0] = const.load v1;\n        evm_stop;\n" == "return []"
#guard isStuck (cZOut "        v1.constref<[*i8; 0]> = const.ref $z0;\n        evm_stop;\n")
#guard isStuck (cZOut "        v1.constref<[unit; 0]> = const.ref $z1;\n        evm_stop;\n")
#guard isStuck (cZOut "        v1.constref<[constref<i256>; 0]> = const.ref $z2;\n        evm_stop;\n")
#guard isStuck (cZOut "        v1.constref<[@missing; 0]> = const.ref $z3;\n        evm_stop;\n")
#guard isStuck (cZOut "        v1.constref<[[objref<i8>; 0]; 2]> = const.ref $z6;\n        evm_stop;\n")
-- `Ty.constData` is `Ty.encodable` (`Global.lean`) but for `i1`, which the data section has no encoding of.
def cStructs : List (String × List Ty) := [("p", [.int 64, .int 256]), ("q", [.struct "p", .int 8]),
  ("r", [.ptr (.int 8)]), ("i", [.int 1])]
#guard [Ty.int 8, .int 256, .int 7, .array (.int 64) 3, .array (.int 64) 0, .array (.ptr (.int 8)) 0,
    .array (.array (.int 8) 2) 3, .array .unit 0, .array (.struct "missing") 0, .struct "p",
    .struct "q", .struct "r", .struct "missing", .array (.struct "q") 2, .ptr (.int 8), .unit,
    .constRef (.int 8), .array (.constRef (.int 8)) 0, .objRef (.int 8)].all fun t =>
  Ty.constData cStructs 64 t == Ty.encodable cStructs 64 t
#guard Ty.constData cStructs 64 (.int 1) && !Ty.encodable cStructs 64 (.int 1)
#guard Ty.constData cStructs 64 (.struct "i") && !Ty.encodable cStructs 64 (.struct "i")
-- A `constref` has no storage in H, so nothing allocates one or a type that holds one (review 92 H5):
-- `alloca`, `obj.alloc` and `agg.make` at such a type are stuck.
def cHMod (body : String) : String :=
  modText [tgt, "type @h = {constref<i256>};", "global private const i256 $g = 42;"] [prog body]
def cHOut (body : String) : String := outcomeOf true apart (hobj (cHMod body))
#guard isStuck (cHOut "        v1.*@h = alloca @h;\n        evm_stop;\n")
#guard isStuck (cHOut "        v1.objref<@h> = obj.alloc @h;\n        evm_stop;\n")
#guard isStuck (cHOut "        v1.*constref<i256> = alloca constref<i256>;\n        evm_stop;\n")
#guard isStuck (cHOut "        v1.constref<i256> = const.ref $g;\n        v2.@h = agg.make @h v1;\n        evm_stop;\n")


/-! ### Enum values in objects (E3b): `obj.store` and `obj.load` at types that hold an enum

`obj.store` writes the tag and the active variant's fields (written), and the rest of the enum's size
(the inactive payload) as poison cells (`enumPad`): a raw read of them, typed or of bytes, is `ub`, and so is
`obj.load` of them.  `obj.load` demands the tag and the active variant's cells only. -/

def enumOutA (body : String) : String := outcome apart (enumMod body)

-- review 90's CE-1: store `#b 42`, then `#a`, and read the cell of `#b`'s field through `enum.proj` + `obj.materialize.stack`:
-- the cell is poison: `ub`, not the stale 42
private def ce1 : String :=
  "        v1.objref<@e2> = obj.alloc @e2;\n        v2.@e2 = enum.make @e2 #b 42.i256;\n        obj.store v1 v2;\n        v3.@e2 = enum.make @e2 #a;\n        obj.store v1 v3;\n        v4.objref<i256> = enum.proj v1 #b 0.i256;\n        v5.*i256 = obj.materialize.stack v4;\n        v6.i256 = mload v5 i256;\n" ++ ret1 "v6"
#guard enumOutA ce1 == "ub"
-- the same with the first store `#a` alone (nothing stale): still poison
#guard enumOutA ("        v1.objref<@e2> = obj.alloc @e2;\n        v3.@e2 = enum.make @e2 #a;\n        obj.store v1 v3;\n        v4.objref<i256> = enum.proj v1 #b 0.i256;\n        v5.*i256 = obj.materialize.stack v4;\n        v6.i256 = mload v5 i256;\n" ++ ret1 "v6") == "ub"
-- the padding is unwritten: `obj.load` of the whole payload of `#b` after storing `#a` is `ub` (the loaded variant is `#a`: it is fine)
#guard enumOutA ("        v1.objref<@e2> = obj.alloc @e2;\n        v3.@e2 = enum.make @e2 #a;\n        obj.store v1 v3;\n        v4.@e2 = obj.load v1;\n        v5.i1 = enum.is_variant v4 #a;\n        v6.i256 = zext v5 i256;\n" ++ ret1 "v6") == "return [1]"
-- review 90's CE-3: the sibling field's pointer minus 96 reaches the padding of the enum field of the struct `@w`: `ub`
private def ce3 : String :=
  "        v1.objref<@w> = obj.alloc @w;\n        v2.objref<@e3> = obj.proj v1 0.i256;\n        v3.@e3 = enum.make @e3 #y 5.i8 zero.@p;\n        obj.store v2 v3;\n        v4.@e3 = enum.make @e3 #x;\n        obj.store v2 v4;\n        v5.objref<i256> = obj.proj v1 1.i256;\n        v6.*i256 = obj.materialize.stack v5;\n        v7.i256 = ptr_to_int v6 i256;\n        v8.i256 = sub v7 96.i256;\n        v9.*i256 = int_to_ptr v8 *i256;\n        v10.i256 = mload v9 i256;\n" ++ ret1 "v10"
#guard enumOutA ce3 == "ub"
-- store then load round trip of each variant of `@e3`
#guard enumOutA ("        v1.objref<@e3> = obj.alloc @e3;\n        v2.@e3 = enum.make @e3 #y 5.i8 zero.@p;\n        obj.store v1 v2;\n        v3.@e3 = obj.load v1;\n        v4.i8 = enum.extract v3 #y 0.i256;\n        v5.i256 = zext v4 i256;\n" ++ ret1 "v5") == "return [5]"
#guard enumOutA ("        v1.objref<@e3> = obj.alloc @e3;\n        v2.@e3 = enum.make @e3 #z;\n        obj.store v1 v2;\n        v3.@e3 = obj.load v1;\n        v4.enumtag(@e3) = enum.tag v3;\n        v5.i256 = zext v4 i256;\n" ++ ret1 "v5") == "return [2]"
-- a struct with an enum field: the field after the enum is at the enum's size, whatever the variant stored
#guard enumOutA ("        v1.objref<@w> = obj.alloc @w;\n        v2.objref<@e3> = obj.proj v1 0.i256;\n        v3.@e3 = enum.make @e3 #x;\n        obj.store v2 v3;\n        v4.objref<i256> = obj.proj v1 1.i256;\n        obj.store v4 77.i256;\n        v5.@w = obj.load v1;\n        v6.i256 = extract_value v5 1.i256;\n" ++ ret1 "v6") == "return [77]"
#guard enumOutA ("        v1.objref<@w> = obj.alloc @w;\n        v2.objref<@e3> = obj.proj v1 0.i256;\n        v3.@e3 = enum.make @e3 #x;\n        obj.store v2 v3;\n        v4.objref<i256> = obj.proj v1 1.i256;\n        obj.store v4 77.i256;\n        v5.*i256 = obj.materialize.stack v4;\n        v6.i256 = mload v5 i256;\n" ++ ret1 "v6") == "return [77]"
-- an array of enums
#guard enumOutA ("        v1.objref<[@e2; 2]> = obj.alloc [@e2; 2];\n        v2.objref<@e2> = obj.index v1 0.i256;\n        v3.@e2 = enum.make @e2 #a;\n        obj.store v2 v3;\n        v4.objref<@e2> = obj.index v1 1.i256;\n        v5.@e2 = enum.make @e2 #b 31.i256;\n        obj.store v4 v5;\n        v6.[@e2; 2] = obj.load v1;\n        v7.@e2 = extract_value v6 1.i256;\n        v8.i256 = enum.extract v7 #b 0.i256;\n" ++ ret1 "v8") == "return [31]"
-- an unwritten tag, a tag word that is no variant (written raw), an unwritten active cell: `obj.load` is `ub`
#guard enumOutA "        v1.objref<@e3> = obj.alloc @e3;\n        v2.@e3 = obj.load v1;\n        evm_stop;\n" == "ub"
#guard enumOutA "        v1.objref<@e3> = obj.alloc @e3;\n        v2.*@e3 = obj.materialize.stack v1;\n        mstore v2 5.i256 i256;\n        v3.@e3 = obj.load v1;\n        evm_stop;\n" == "ub"
#guard enumOutA "        v1.objref<@e3> = obj.alloc @e3;\n        v2.*@e3 = obj.materialize.stack v1;\n        mstore v2 1.i256 i256;\n        v3.@e3 = obj.load v1;\n        evm_stop;\n" == "ub"
#guard enumOutA "        v1.objref<@e3> = obj.alloc @e3;\n        v2.*@e3 = obj.materialize.stack v1;\n        mstore v2 0.i256 i256;\n        v3.@e3 = obj.load v1;\n        evm_stop;\n" == "return []"
-- raw `mstore` and `mload` at a type that holds an enum are not defined (stuck), as `alloca` of one is: only the object's access is
#guard isStuck (enumOutA "        v1.*@e2 = alloca @e2;\n        v2.@e2 = enum.make @e2 #a;\n        mstore v1 v2 @e2;\n        evm_stop;\n")
#guard isStuck (enumOutA "        v1.*@e2 = alloca @e2;\n        v2.@e2 = mload v1 @e2;\n        evm_stop;\n")


/-! ### `agg.make` at a type that holds an enum

An aggregate with an enum field is ordinary IR; the corpus has three: `Bn254Add`'s `add__g2cdf` (`agg.make
@layout_13` of two enums) and `msg_enum_field/Paymaster`'s `decode_error` (`agg.make @layout_5` of two enums and
two integers).  The value is the fields' values; its type is a type of H's values (`vType`), not of raw memory. -/

def aggEnumMod (body : String) : String :=
  modText (enumDecls ++ ["type @ee = {@e2, @e2};", "type @pe = {@e3, @e2, i256, i256};"]) [prog body]
def aggEnumOut (body : String) : String := outcome apart (aggEnumMod body)

-- `Bn254Add`'s shape: two enums
#guard aggEnumOut ("        v1.@e2 = enum.make @e2 #a;\n        v2.@e2 = enum.make @e2 #b 5.i256;\n        v3.@ee = agg.make @ee v1 v2;\n        v4.@e2 = extract_value v3 1.i256;\n        v5.i256 = enum.extract v4 #b 0.i256;\n" ++ ret1 "v5") == "return [5]"
-- `Paymaster`'s shape: two enums and two integers
#guard aggEnumOut ("        v1.@e3 = enum.make @e3 #z;\n        v2.@e2 = enum.make @e2 #a;\n        v3.@pe = agg.make @pe v1 v2 7.i256 8.i256;\n        v4.i256 = extract_value v3 3.i256;\n" ++ ret1 "v4") == "return [8]"
#guard aggEnumOut ("        v1.@e3 = enum.make @e3 #z;\n        v2.@e2 = enum.make @e2 #a;\n        v3.@pe = agg.make @pe v1 v2 7.i256 8.i256;\n        v4.@e3 = extract_value v3 0.i256;\n        v5.enumtag(@e3) = enum.tag v4;\n        v6.i256 = zext v5 i256;\n" ++ ret1 "v6") == "return [2]"
-- stored into an object and loaded back
#guard aggEnumOut ("        v1.@e2 = enum.make @e2 #a;\n        v2.@e2 = enum.make @e2 #b 5.i256;\n        v3.@ee = agg.make @ee v1 v2;\n        v4.objref<@ee> = obj.alloc @ee;\n        obj.store v4 v3;\n        v5.@ee = obj.load v4;\n        v6.@e2 = extract_value v5 1.i256;\n        v7.i256 = enum.extract v6 #b 0.i256;\n" ++ ret1 "v7") == "return [5]"
#guard aggEnumOut ("        v1.@e3 = enum.make @e3 #z;\n        v2.@e2 = enum.make @e2 #a;\n        v3.@pe = agg.make @pe v1 v2 7.i256 8.i256;\n        v4.objref<@pe> = obj.alloc @pe;\n        obj.store v4 v3;\n        v5.@pe = obj.load v4;\n        v6.i256 = extract_value v5 2.i256;\n" ++ ret1 "v6") == "return [7]"
-- fields that do not fit, a type that holds no enum and a struct of another shape: still stuck
#guard isStuck (aggEnumOut "        v1.@e2 = enum.make @e2 #a;\n        v3.@ee = agg.make @ee v1 7.i256;\n        evm_stop;\n")
#guard isStuck (aggEnumOut "        v1.@e2 = enum.make @e2 #a;\n        v3.@ee = agg.make @ee v1;\n        evm_stop;\n")


/-! ### Poison: the inactive payload of an enum is a cell no read may see

`obj.store` of an enum value writes `MByte.poison` over the payload words the variant does not use.  A read of
a poison cell is `ub` for every reading instruction (`State.load`, `State.readBytes`), a copy of one
(`evm_mcopy`) is a poison cell, and a write over one writes a plain cell.  Each test is a pair: the reading
instruction over the poison cells is `ub`, and the same instruction over cells written afterwards is not. -/

/-- A store of `#a` of `@e2` (the payload word of `#b` is poison), then `v5`, the raw pointer to that word. -/
def poisoned : String :=
  "        v1.objref<@e2> = obj.alloc @e2;\n        v3.@e2 = enum.make @e2 #a;\n        obj.store v1 v3;\n        v4.objref<i256> = enum.proj v1 #b 0.i256;\n        v5.*i256 = obj.materialize.stack v4;\n"

/-- The same, then the word is written. -/
def cleaned : String := poisoned ++ "        mstore v5 1.i256 i256;\n"

def poisonOut (rest : String) : String := enumOutA (poisoned ++ rest)
def cleanOut (rest : String) : String := enumOutA (cleaned ++ rest)

/-- A reading instruction `r` (a statement or a terminator, after the words `v5`): `ub` over the poison and
    defined, ending as `ok` says, over the written word. -/
def readsPoison (r : String) (ok : String → Bool) : Bool :=
  poisonOut r == "ub" && ok (cleanOut r)

-- typed loads, at every width and at a pointer type
#guard ["i1", "i8", "i16", "i32", "i64", "i128", "i256", "*i256"].all fun t =>
  readsPoison s!"        v6.{t} = mload v5 {t};\n        evm_stop;\n" (· == "return []")
-- the bytes a world operation takes
#guard readsPoison "        v6.i256 = evm_mload_bytes v5 32.i256;\n        evm_stop;\n" (· == "return []")
#guard readsPoison "        v6.i256 = evm_mload_bytes v5 1.i256;\n        evm_stop;\n" (· == "return []")
#guard readsPoison "        v6.i256 = evm_keccak256 v5 32.i256;\n        evm_stop;\n" (· == "return []")
#guard readsPoison "        evm_log0 v5 32.i256;\n        evm_stop;\n" (· == "return []")
#guard readsPoison "        v6.i256 = evm_create 0.i256 v5 32.i256;\n        evm_stop;\n" (· == "diverge")
#guard readsPoison "        v6.i256 = evm_create2 0.i256 v5 32.i256 0.i256;\n        evm_stop;\n" (· == "diverge")
-- a call's input, whatever the call
#guard readsPoison "        v6.i256 = evm_call 0.i256 0.i256 0.i256 v5 32.i256 0.i256 0.i256;\n        evm_stop;\n" (· == "diverge")
#guard readsPoison "        v6.i256 = evm_static_call 0.i256 0.i256 v5 32.i256 0.i256 0.i256;\n        evm_stop;\n" (· == "diverge")
#guard readsPoison "        v6.i256 = evm_delegate_call 0.i256 0.i256 v5 32.i256 0.i256 0.i256;\n        evm_stop;\n" (· == "diverge")
#guard readsPoison "        v6.i256 = evm_call_code 0.i256 0.i256 0.i256 v5 32.i256 0.i256 0.i256;\n        evm_stop;\n" (· == "diverge")
-- the terminals that return or revert memory
#guard readsPoison "        evm_return v5 32.i256;\n" (·.startsWith "return [0")
#guard readsPoison "        evm_revert v5 32.i256;\n" (·.startsWith "revert [0")
-- `obj.load` of the cells (they are unwritten: U2a), and of the field of the inactive variant
#guard poisonOut "        v6.i256 = obj.load v4;\n        evm_stop;\n" == "ub"
#guard enumOutA (cleaned ++ "        v6.i256 = obj.load v4;\n        evm_stop;\n") == "return []"
-- a copy of poison is poison: the copy is not `ub`, a read of it is, and a copy over poison clears it
#guard poisonOut "        v6.*i256 = alloca i256;\n        evm_mcopy v6 v5 32.i256;\n        evm_stop;\n" == "return []"
#guard poisonOut "        v6.*i256 = alloca i256;\n        evm_mcopy v6 v5 32.i256;\n        v7.i256 = mload v6 i256;\n        evm_stop;\n" == "ub"
#guard poisonOut "        v6.*i256 = alloca i256;\n        mstore v6 5.i256 i256;\n        evm_mcopy v5 v6 32.i256;\n        v7.i256 = mload v5 i256;\n        evm_stop;\n" == "return []"
-- a write over the poison clears exactly the cells it writes
#guard poisonOut ("        mstore v5 7.i256 i256;\n        v6.i256 = mload v5 i256;\n" ++ ret1 "v6") == "return [7]"
#guard poisonOut ("        v8.i256 = ptr_to_int v5 i256;\n        evm_mstore8 v8 5.i256;\n        v6.i256 = evm_mload_bytes v5 1.i256;\n" ++ ret1 "v6") == "return [5]"
#guard poisonOut "        v8.i256 = ptr_to_int v5 i256;\n        evm_mstore8 v8 5.i256;\n        v6.i256 = evm_mload_bytes v5 2.i256;\n        evm_stop;\n" == "ub"
#guard poisonOut "        evm_calldata_copy v5 0.i256 32.i256;\n        v6.i256 = mload v5 i256;\n        evm_stop;\n" == "return []"
#guard poisonOut "        v3.i256 = evm_code_size;\n        evm_code_copy v5 v3 32.i256;\n        v6.i256 = mload v5 i256;\n        evm_stop;\n" == "return []"
#guard poisonOut "        evm_ext_code_copy 0.i256 v5 0.i256 32.i256;\n        v6.i256 = mload v5 i256;\n        evm_stop;\n" == "return []"
-- an `obj.store` of the field, and of another variant, over it
#guard poisonOut ("        obj.store v4 9.i256;\n        v6.i256 = obj.load v4;\n" ++ ret1 "v6") == "return [9]"
#guard enumOutA ("        v1.objref<@e2> = obj.alloc @e2;\n        v2.@e2 = enum.make @e2 #a;\n        obj.store v1 v2;\n        v3.@e2 = enum.make @e2 #b 6.i256;\n        obj.store v1 v3;\n        v4.@e2 = obj.load v1;\n        v5.i256 = enum.extract v4 #b 0.i256;\n" ++ ret1 "v5") == "return [6]"
-- re-store of another variant poisons what the new one does not use: `#b 6` then `#a`
#guard enumOutA ("        v1.objref<@e2> = obj.alloc @e2;\n        v3.@e2 = enum.make @e2 #b 6.i256;\n        obj.store v1 v3;\n        v2.@e2 = enum.make @e2 #a;\n        obj.store v1 v2;\n        v4.objref<i256> = enum.proj v1 #b 0.i256;\n        v5.*i256 = obj.materialize.stack v4;\n        v6.i256 = mload v5 i256;\n" ++ ret1 "v6") == "ub"
-- `enum.get_tag` and `enum.assert_variant_ref` look at the tag cells only: poison elsewhere does not matter
#guard enumOutA ("        v1.objref<@e2> = obj.alloc @e2;\n        v3.@e2 = enum.make @e2 #a;\n        obj.store v1 v3;\n        v4.enumtag(@e2) = enum.get_tag v1;\n        v5.i256 = zext v4 i256;\n" ++ ret1 "v5") == "return [0]"

-- nested: an enum in the active variant of another is stored in its own right, its padding is poison, and the
-- outer one's padding is the words past the active variant's size
def nestDecls : List String := enumDecls ++ ["type @n = enum {", "    #m(@e2),", "    #o,", "};"]
def nestOut (body : String) : String := outcome apart (modText nestDecls [prog body])
-- `#m (#a)`: the tag of `@n` (offset 0) and the tag of `@e2` (offset 32) are written, the word at 64 is poison
private def nested : String :=
  "        v1.objref<@n> = obj.alloc @n;\n        v2.@e2 = enum.make @e2 #a;\n        v3.@n = enum.make @n #m v2;\n        obj.store v1 v3;\n        v4.objref<@e2> = enum.proj v1 #m 0.i256;\n        v5.*@e2 = obj.materialize.stack v4;\n        v6.*i256 = bitcast v5 *i256;\n"
#guard nestOut (nested ++ "        v7.i256 = mload v6 i256;\n" ++ ret1 "v7") == "return [0]"
#guard nestOut (nested ++ "        v7.*i256 = gep v6 1.i64;\n        v8.i256 = mload v7 i256;\n" ++ ret1 "v8") == "ub"
-- `#m (#b 5)` has no poison, and storing `#o` over it poisons the whole payload
#guard nestOut ("        v1.objref<@n> = obj.alloc @n;\n        v2.@e2 = enum.make @e2 #b 5.i256;\n        v3.@n = enum.make @n #m v2;\n        obj.store v1 v3;\n        v4.objref<@e2> = enum.proj v1 #m 0.i256;\n        v5.*@e2 = obj.materialize.stack v4;\n        v6.*i256 = bitcast v5 *i256;\n        v7.*i256 = gep v6 1.i64;\n        v8.i256 = mload v7 i256;\n" ++ ret1 "v8") == "return [5]"
#guard nestOut ("        v1.objref<@n> = obj.alloc @n;\n        v2.@e2 = enum.make @e2 #b 5.i256;\n        v3.@n = enum.make @n #m v2;\n        obj.store v1 v3;\n        v9.@n = enum.make @n #o;\n        obj.store v1 v9;\n        v4.objref<@e2> = enum.proj v1 #m 0.i256;\n        v5.*@e2 = obj.materialize.stack v4;\n        v6.*i256 = bitcast v5 *i256;\n        v7.*i256 = gep v6 1.i64;\n        v8.i256 = mload v7 i256;\n" ++ ret1 "v8") == "ub"

/-! #### The counterexamples of review 90 and review 96

CE-4 (review 96): the stale cells after `#b (ptr_to_int p)` then `#a` are poison in the input, where the lowered
output keeps the fragments of `p`; the input is `ub` where the output is, so the output's `ub` is excused.  The
input of CE-4, and of its second mechanism (a pointer written raw through the sibling field's pointer minus 32),
end `ub`; the outputs, as `obj_lower` emits them, end `ub` too. -/

def ceDecls : List String :=
  enumDecls ++ ["type @l2 = {i1, i256};", "type @ee = enum {", "    #a,", "    #b(i8),", "};", "type @ll = {i1, i256};",
    "type @ws = {@ee, i256};", "type @lws = {@ll, i256};"]

/-- An oracle: block 0 (the `alloca` of the program) at the address `a`, the others far apart. -/
def ceO (a : Nat) : Oracle :=
  { addr := fun i => if i.id == 0 then a else 2 ^ 200 * (i.id + 1), fresh := fun _ _ => 0xab }

def ceMod (fn : String) : String := modText ceDecls [fn]

def ce4In (a : Nat) : String := ceMod s!"func private %main() \{
    block0:
        v0.*i256 = alloca i256;
        v1.i256 = ptr_to_int v0 i256;
        v2.objref<@e2> = obj.alloc @e2;
        v3.@e2 = enum.make @e2 #b v1;
        obj.store v2 v3;
        v4.@e2 = enum.make @e2 #a;
        obj.store v2 v4;
        v5.objref<i256> = enum.proj v2 #b 0.i256;
        v6.*i256 = obj.materialize.stack v5;
        v7.i256 = mload v6 i256;
        v8.i1 = eq v7 {a}.i256;
        br v8 block1 block2;
    block1:
        v9.*i8 = bitcast v6 *i8;
        v10.i8 = mload v9 i8;
        evm_stop;
    block2:
        evm_stop;
}
"

/-- The output: `obj.alloc` an `alloca` of the lowered struct, each folded store the `mstore`s of the payload
    then of the tag (the store of `#a` has no payload), `enum.proj` a `gep`, `obj.materialize.stack` an alias. -/
def ce4Out (a : Nat) : String := ceMod s!"func private %main() \{
    block0:
        v0.*i256 = alloca i256;
        v1.i256 = ptr_to_int v0 i256;
        v2.*@l2 = alloca @l2;
        v20.*i256 = gep v2 0.i64 1.i64;
        mstore v20 v1 i256;
        v21.*i1 = gep v2 0.i64 0.i64;
        mstore v21 1.i1 i1;
        v22.*i1 = gep v2 0.i64 0.i64;
        mstore v22 0.i1 i1;
        v5.*i256 = gep v2 0.i64 1.i64;
        v7.i256 = mload v5 i256;
        v8.i1 = eq v7 {a}.i256;
        br v8 block1 block2;
    block1:
        v9.*i8 = bitcast v5 *i8;
        v10.i8 = mload v9 i8;
        evm_stop;
    block2:
        evm_stop;
}
"

def mech2In (a : Nat) : String := ceMod s!"func private %main() \{
    block0:
        v0.*i256 = alloca i256;
        v1.objref<@ws> = obj.alloc @ws;
        v2.objref<@ee> = obj.proj v1 0.i256;
        v3.@ee = enum.make @ee #a;
        obj.store v2 v3;
        v4.objref<i256> = obj.proj v1 1.i256;
        v5.*i256 = obj.materialize.stack v4;
        v6.i256 = ptr_to_int v5 i256;
        v7.i256 = sub v6 32.i256;
        v8.*i256 = int_to_ptr v7 *i256;
        v9.i256 = ptr_to_int v0 i256;
        mstore v8 v9 i256;
        v10.@ee = enum.make @ee #a;
        obj.store v2 v10;
        v11.i256 = mload v8 i256;
        v12.i1 = eq v11 {a}.i256;
        br v12 block1 block2;
    block1:
        v13.*i8 = bitcast v8 *i8;
        v14.i8 = mload v13 i8;
        evm_stop;
    block2:
        evm_stop;
}
"

def mech2Out (a : Nat) : String := ceMod s!"func private %main() \{
    block0:
        v0.*i256 = alloca i256;
        v1.*@lws = alloca @lws;
        v2.*@ll = gep v1 0.i64 0.i64;
        v20.*i1 = gep v2 0.i64 0.i64;
        mstore v20 0.i1 i1;
        v5.*i256 = gep v1 0.i64 1.i64;
        v6.i256 = ptr_to_int v5 i256;
        v7.i256 = sub v6 32.i256;
        v8.*i256 = int_to_ptr v7 *i256;
        v9.i256 = ptr_to_int v0 i256;
        mstore v8 v9 i256;
        v21.*i1 = gep v2 0.i64 0.i64;
        mstore v21 0.i1 i1;
        v11.i256 = mload v8 i256;
        v12.i1 = eq v11 {a}.i256;
        br v12 block1 block2;
    block1:
        v13.*i8 = bitcast v8 *i8;
        v14.i8 = mload v13 i8;
        evm_stop;
    block2:
        evm_stop;
}
"

-- the inputs read poison: `ub` (whatever the address of the `alloca`), which excuses the outputs' `ub`
#guard outcome (ceO 0x80) (ce4In 128) == "ub"
#guard outcome (ceO 5) (ce4In 5) == "ub"
#guard outcome (ceO 0x80) (mech2In 128) == "ub"
-- the outputs, which keep the stale fragments, end `ub` at the narrow load of them
#guard outcome (ceO 0x80) (ce4Out 128) == "ub"
#guard outcome (ceO 5) (ce4Out 5) == "ub"
#guard outcome (ceO 0x80) (mech2Out 128) == "ub"

end Fe.Sonatina.H.Tests
