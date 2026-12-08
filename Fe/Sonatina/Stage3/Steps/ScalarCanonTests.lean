import Fe.Sonatina.Stage3.Steps.ScalarCanon
import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.Cfg.AdceHTests
import Fe.Sonatina.H.Tests

/-!
# Tests of the check of `scalar_canonicalize` (`Stage3/Steps/ScalarCanon.lean`, `s3/aggcomb`)

`ScalarCanon.checkFunc` on hand-written pairs in the IR text syntax, then the identities run by H on both sides.

Accepted: `and (shr k x) 255` as `evm_byte` at the ends of its range (`k = 0`, `8`, `56`, `248`); `sar k (shl k x)` as `evm_signextend`
(`k = 8`, `192`, `248`); `mul x 2^j` as `shl j x`, the constant first or second, at `j = 1` and `j = 254`; a `mul` of two
immediates, the left one taken first when both are powers of two; a `mul` by 1 left alone (also of two immediates); `evm_udiv x 2^j`
as `shr j x` and `evm_umod x 2^j` as `and x (2^j - 1)` from `j = 1` to `j = 254`, of a variable or an immediate; the shifted temporary
kept when it has another use; the pair in a block below the entry.

`shl b (shl a x)` as `shl (a + b) x` (`a + b` below 256), at the ends of the range, with the shifted temporary kept for another use, and on
a pointer operand (`shl` computes on the word: the identity is a value equality).

A statement between the two of a pair does not stop the rewrite when it keeps the state (`keepsState`: arithmetic, comparisons, casts,
`sym_addr`, ...) and binds neither the shifted value nor the variable the first statement reads: the pair, `and (shr k x) 255` and the
rest of the table are then rewritten across it.

Refused (the pass's output differs from what the check rewrites): a shift amount that is no multiple of 8 or is 256 or more; `sar` and
`shl` by different amounts, or by 0; a `mul` by something that is no power of two, by 0, by 1 as `shl 0` (the pass leaves it), or at a
narrow type; a `mul` of two powers of two shifted by the right one; an `evm_udiv` or `evm_umod` by 1 (the pass leaves it), by 0, by no power of two, with the power of two as the
dividend, by the wrong amount or mask, or at a narrow type; a narrow `shr` or `shl` pair; a `shl` pair
whose amounts add up to 256 or more; a call, a store, an allocation or a load between the two of a pair; a statement between that binds
the shifted value or the variable it reads.

Identities: on each state (words at the ends of the range, a byte pattern, a pointer, a narrow integer) the program with the pair and
the program with the rewritten instruction have the same outcome (a returned word, or the same stuck outcome).
-/

namespace Fe.Sonatina.Stage3.Place.ScalarCanon.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests

/-- The text reads as a module with a function.  (`readMod` and `H.Tests.obj` give the default, empty function when a text does not
    parse, which would make a refusal or an equality of outcomes hold for nothing: every helper below asks for this first.) -/
def reads (types : List String) (text : String) : Bool :=
  match H.Parse.parseModule (hdr types ++ text) with
  | .ok m => !m.funcs.isEmpty
  | .error _ => false

#guard !reads [] "func nonsense"
#guard !reads [] "func private %main(v0.i256) -> i256 {\n    block0:\n        v1.i256 = add v0 99999999999999999999999999999999999999999999999999999999999999999999999999999999.i256;\n        return v1;\n}\n"

def why (pre post : String) : Option String :=
  let (s, g, f) := readMod [] pre
  whyFunc s g f (readFn [] post).2

def agree (pre post : String) : Bool :=
  let (s, g, f) := readMod [] pre
  checkFunc s g f (readFn [] post).2 == (why pre post).isNone

def accepts (pre post : String) : Bool :=
  let (s, g, f) := readMod [] pre
  (reads [] pre && reads [] post && checkFunc s g f (readFn [] post).2 && agree pre post) ||
    dbgTrace s!"rejected: {repr (why pre post)}" fun _ => false

def refuses (pre post : String) : Bool :=
  let (s, g, f) := readMod [] pre
  (reads [] pre && reads [] post && !checkFunc s g f (readFn [] post).2 && agree pre post) ||
    dbgTrace "accepted, or a text does not parse" fun _ => false

/-! ## `and (shr k x) 255` -/

def preByte (k : Nat) (ty : String := "i256") : String := s!"
func private %main(v0.{ty}) -> i256 \{
    block0:
        v1.{ty} = shr {k}.{ty} v0;
        v2.{ty} = and v1 255.{ty};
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

-- the byte index is `(248 - k) / 8`: the ends of the range and the middle
#guard accepts (preByte 56) (postByte 24)
#guard accepts (preByte 248) (postByte 0)
#guard accepts (preByte 0) (postByte 31)
#guard accepts (preByte 8) (postByte 30)
-- the wrong index
#guard refuses (preByte 56) (postByte 25)
#guard refuses (preByte 56) (postByte 31)
-- a shift amount that is no multiple of 8, or is 256 or more, is no byte (`evm_byte` of an index of 32 or more is 0)
#guard refuses (preByte 7) (postByte 31)
#guard refuses (preByte 255) (postByte 0)
#guard refuses (preByte 256) (postByte 0)
#guard refuses (preByte 256) (postByte 32)
#guard refuses (preByte 252) (postByte 0)
-- a narrow pair: the checker rewrites only `i256`
#guard refuses (preByte 56 "i128") (postByte 24)
-- the shifted temporary also read elsewhere: it stays, the `and` is rewritten
#guard accepts (preByte 56 |>.replace "v3.i256 = add v2 v2;" "v3.i256 = add v2 v1;")
  ((postByte 24).replace "v2.i256 = evm_byte 24.i256 v0;" "v1.i256 = shr 56.i256 v0;\n        v2.i256 = evm_byte 24.i256 v0;"
    |>.replace "v3.i256 = add v2 v2;" "v3.i256 = add v2 v1;")
-- a statement that keeps the state between the two (here arithmetic that reads neither): the pair is rewritten all the same
#guard accepts (preByte 56 |>.replace "v2.i256 = and v1 255.i256;" "v8.i256 = add v0 1.i256;\n        v2.i256 = and v1 255.i256;")
  ((postByte 24).replace "v2.i256 = evm_byte 24.i256 v0;" "v8.i256 = add v0 1.i256;\n        v2.i256 = evm_byte 24.i256 v0;")
-- a statement that may change the state between the two: no pair (a call)
#guard refuses (preByte 56 |>.replace "v2.i256 = and v1 255.i256;" "v8.i256 = call %g v0;\n        v2.i256 = and v1 255.i256;")
  ((postByte 24).replace "v2.i256 = evm_byte 24.i256 v0;" "v8.i256 = call %g v0;\n        v2.i256 = evm_byte 24.i256 v0;")

/-! ## `sar k (shl k x)` -/

def preSext (k k' : Nat) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
        v1.i256 = shl {k}.i256 v0;
        v2.i256 = sar {k'}.i256 v1;
        v3.i256 = add v2 v2;
        return v3;
}
"

def postSext (b : Nat) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
        v2.i256 = evm_signextend {b}.i256 v0;
        v3.i256 = add v2 v2;
        return v3;
}
"

#guard accepts (preSext 248 248) (postSext 0)
#guard accepts (preSext 192 192) (postSext 7)
#guard accepts (preSext 8 8) (postSext 30)
-- the size operand `b = (248 - k) / 8` is 31 or more only for `k = 0`, which is the identity; not rewritten
#guard refuses (preSext 0 0) (postSext 31)
#guard refuses (preSext 256 256) (postSext 0)
#guard refuses (preSext 7 7) (postSext 30)
#guard refuses (preSext 192 192) (postSext 8)
-- different amounts
#guard refuses (preSext 192 200) (postSext 7)
#guard refuses (preSext 200 192) (postSext 7)

/-! ## `mul x 2^j` -/

def preMul (m : String) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
        v2.i256 = {m};
        v3.i256 = add v2 v2;
        return v3;
}
"

def postMul (j : Nat) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
        v2.i256 = shl {j}.i256 v0;
        v3.i256 = add v2 v2;
        return v3;
}
"

#guard accepts (preMul "mul v0 32.i256") (postMul 5)
#guard accepts (preMul "mul 32.i256 v0") (postMul 5)
-- a `mul` by 1 is left alone, as the pass's `nontrivial_pow2_shift` leaves it
#guard refuses (preMul "mul v0 1.i256") (postMul 0)
#guard accepts (preMul "mul v0 1.i256") (preMul "mul v0 1.i256")
#guard accepts (preMul "mul 1.i256 v0") (preMul "mul 1.i256 v0")
#guard accepts (preMul "mul 1.i256 10.i256") (preMul "mul 1.i256 10.i256")
#guard accepts (preMul "mul 1.i256 2.i256") (preMul "shl 1.i256 1.i256")
-- (`2 ^ 255` is no immediate of the text syntax; `2 ^ 254` is the largest power of two it has)
#guard accepts (preMul "mul v0 28948022309329048855892746252171976963317496166410141009864396001978282409984.i256") (postMul 254)
#guard refuses (preMul "mul v0 0.i256") (postMul 0)
#guard refuses (preMul "mul v0 3.i256") (postMul 1)
#guard refuses (preMul "mul v0 32.i256") (postMul 6)
-- a narrow `mul`
#guard refuses ((preMul "mul v0 32.i128").replace "v2.i256" "v2.i128") (postMul 5)
-- two immediates: the left one first, as the pass's `mul_pow2_rewrite`
#guard accepts (preMul "mul 2.i256 1000.i256") (preMul "shl 1.i256 1000.i256")
#guard accepts (preMul "mul 1000.i256 2.i256") (preMul "shl 1.i256 1000.i256")
#guard accepts (preMul "mul 2.i256 8.i256") (preMul "shl 1.i256 8.i256")
#guard refuses (preMul "mul 2.i256 8.i256") (preMul "shl 3.i256 2.i256")
#guard refuses (preMul "mul 3.i256 1000.i256") (preMul "shl 0.i256 3000.i256")

/-! ## `evm_udiv x 2^j` and `evm_umod x 2^j` -/

#guard accepts (preMul "evm_udiv v0 32.i256") (preMul "shr 5.i256 v0")
#guard accepts (preMul "evm_udiv v0 2.i256") (preMul "shr 1.i256 v0")
#guard accepts (preMul "evm_udiv v0 28948022309329048855892746252171976963317496166410141009864396001978282409984.i256")
  (preMul "shr 254.i256 v0")
#guard accepts (preMul "evm_umod v0 32.i256") (preMul "and v0 31.i256")
#guard accepts (preMul "evm_umod v0 2.i256") (preMul "and v0 1.i256")
#guard accepts (preMul "evm_umod v0 28948022309329048855892746252171976963317496166410141009864396001978282409984.i256")
  (preMul "and v0 28948022309329048855892746252171976963317496166410141009864396001978282409983.i256")
-- an immediate dividend
#guard accepts (preMul "evm_udiv 1000.i256 8.i256") (preMul "shr 3.i256 1000.i256")
#guard accepts (preMul "evm_umod 1000.i256 8.i256") (preMul "and 1000.i256 7.i256")
-- by 1 the pass leaves the statement (`nontrivial_pow2_shift`), and so does the check
#guard accepts (preMul "evm_udiv v0 1.i256") (preMul "evm_udiv v0 1.i256")
#guard refuses (preMul "evm_udiv v0 1.i256") (preMul "shr 0.i256 v0")
#guard refuses (preMul "evm_umod v0 1.i256") (preMul "and v0 0.i256")
-- by 0, by no power of two, the power of two as the dividend
#guard refuses (preMul "evm_udiv v0 0.i256") (preMul "shr 0.i256 v0")
#guard refuses (preMul "evm_udiv v0 3.i256") (preMul "shr 1.i256 v0")
#guard refuses (preMul "evm_umod v0 3.i256") (preMul "and v0 2.i256")
#guard refuses (preMul "evm_udiv 32.i256 v0") (preMul "shr 5.i256 v0")
#guard refuses (preMul "evm_umod 32.i256 v0") (preMul "and v0 31.i256")
-- the wrong amount or mask
#guard refuses (preMul "evm_udiv v0 32.i256") (preMul "shr 6.i256 v0")
#guard refuses (preMul "evm_umod v0 32.i256") (preMul "and v0 32.i256")
#guard refuses (preMul "evm_umod v0 32.i256") (preMul "and v0 63.i256")
-- a narrow division
#guard refuses ((preMul "evm_udiv v0 32.i128").replace "v2.i256" "v2.i128") (preMul "shr 5.i256 v0")
#guard refuses ((preMul "evm_umod v0 32.i128").replace "v2.i256" "v2.i128") (preMul "and v0 31.i256")

/-! ## The identities, run -/

open Fe.Sonatina.H.Tests in
def runs (o : Oracle) (body : String) : String := outcome o (prog body)

def retw (v : String) : String := s!"        evm_return_word {v};\n"

/-- The program with `pair` on the value `x` defined by `def'` (`vx`), and with `single` for it, give one outcome. -/
def norm (o : String) : String := if o.startsWith "stuck" then "stuck" else o

def outcomes (xdef : String) (pair single : String) : List String :=
  [runs H.Tests.apart (xdef ++ pair ++ retw "v2"), runs H.Tests.apart (xdef ++ single ++ retw "v2"),
    runs H.Tests.same (xdef ++ pair ++ retw "v2"), runs H.Tests.same (xdef ++ single ++ retw "v2")]

/-- The two programs have the same outcome under both oracles, and run: a program that does not parse has the outcome
    `stuck no function main` (`H.Tests.obj` reads it as the empty module), which is a failure here and never equal to anything. -/
def agrees (xdef : String) (pair single : String) : Bool :=
  match outcomes xdef pair single with
  | [o1, o2, o3, o4] =>
    !([o1, o2, o3, o4].any fun o => o.startsWith "stuck no function") && norm o1 == norm o2 && norm o3 == norm o4
  | _ => false

def same (xdef : String) (pair single : String) : Bool :=
  agrees xdef pair single || dbgTrace s!"{outcomes xdef pair single}" fun _ => false

-- an `i256` immediate of the text syntax is a signed integer: a word of `2 ^ 255` or more is written negative
def word (n : Nat) : String :=
  if n < 2 ^ 255 then s!"        v0.i256 = add 0.i256 {n}.i256;\n"
  else s!"        v0.i256 = add 0.i256 -{2 ^ 256 - n}.i256;\n"

#guard (runs H.Tests.apart (word (2 ^ 256 - 1) ++ retw "v0")) == s!"return {List.replicate 32 255}"
#guard (runs H.Tests.apart (word (2 ^ 255) ++ retw "v0")) == s!"return {128 :: List.replicate 31 0}"

def states : List Nat :=
  [0, 1, 255, 256, 2 ^ 128, 2 ^ 255 - 1, 2 ^ 255, 2 ^ 256 - 1,
    -- byte `i` is `i + 1`
    (List.range 32).foldl (fun acc i => acc * 256 + (i + 1)) 0]

def bytePair (k : Nat) : String :=
  s!"        v1.i256 = shr {k}.i256 v0;\n        v2.i256 = and v1 255.i256;\n"

def byteOne (k : Nat) : String := s!"        v2.i256 = evm_byte {(248 - k) / 8}.i256 v0;\n"

#guard [0, 8, 56, 120, 248].all fun k => states.all fun x => same (word x) (bytePair k) (byteOne k)

def sextPair (k : Nat) : String :=
  s!"        v1.i256 = shl {k}.i256 v0;\n        v2.i256 = sar {k}.i256 v1;\n"

def sextOne (k : Nat) : String := s!"        v2.i256 = evm_signextend {(248 - k) / 8}.i256 v0;\n"

#guard [8, 64, 192, 248].all fun k => states.all fun x => same (word x) (sextPair k) (sextOne k)

def mulOne (j : Nat) : String := s!"        v2.i256 = mul v0 {2 ^ j}.i256;\n"

def shlOne (j : Nat) : String := s!"        v2.i256 = shl {j}.i256 v0;\n"

#guard [0, 1, 5, 128, 254].all fun j => states.all fun x => same (word x) (mulOne j) (shlOne j)
#guard [0, 1, 5, 128, 254].all fun j => states.all fun x =>
  same (word x) ((mulOne j).replace "mul v0 " "mul " |>.replace s!" {2 ^ j}.i256;" s!" v0;" |>.replace "mul " s!"mul {2 ^ j}.i256 ") (shlOne j)

def udivOne (j : Nat) : String := s!"        v2.i256 = evm_udiv v0 {2 ^ j}.i256;\n"

def shrBy (j : Nat) : String := s!"        v2.i256 = shr {j}.i256 v0;\n"

def umodOne (j : Nat) : String := s!"        v2.i256 = evm_umod v0 {2 ^ j}.i256;\n"

def andOne (j : Nat) : String := s!"        v2.i256 = and v0 {2 ^ j - 1}.i256;\n"

#guard [1, 5, 128, 254].all fun j => states.all fun x => same (word x) (udivOne j) (shrBy j)
#guard [1, 5, 128, 254].all fun j => states.all fun x => same (word x) (umodOne j) (andOne j)

-- a pointer operand: `ptr_to_int` keeps the pointer in an `i256` and the operations compute on its word
def ptrDef : String := "        v9.*i256 = alloca [i256; 4];\n        v0.i256 = ptr_to_int v9 i256;\n"

#guard [0, 8, 56, 248].all fun k => same ptrDef (bytePair k) (byteOne k)
#guard [8, 64, 248].all fun k => same ptrDef (sextPair k) (sextOne k)
#guard [0, 5, 254].all fun j => same ptrDef (mulOne j) (shlOne j)
#guard [1, 5, 254].all fun j => same ptrDef (udivOne j) (shrBy j)
-- (`and` by `2^j - 1` keeps no pointer's origin: only the all-ones mask does)
#guard [1, 5, 254].all fun j => same ptrDef (umodOne j) (andOne j)
-- the word of that pointer, where the two oracles put it, is returned
#guard runs H.Tests.same (ptrDef ++ byteOne 0 ++ retw "v2") != ""

-- a narrow operand: the pair and the rewritten instruction are stuck alike (a narrow value is no `i256` operand)
def narrowDef : String := "        v0.i128 = trunc 5.i256 i128;\n"

#guard [8, 56, 248].all fun k => same narrowDef (bytePair k) (byteOne k)
#guard [8, 64, 248].all fun k => same narrowDef (sextPair k) (sextOne k)
#guard [0, 5].all fun j => same narrowDef (mulOne j) (shlOne j)
#guard [1, 5].all fun j => same narrowDef (udivOne j) (shrBy j)
#guard [1, 5].all fun j => same narrowDef (umodOne j) (andOne j)
#guard (runs H.Tests.apart (narrowDef ++ byteOne 24 ++ retw "v2")).startsWith "stuck"
#guard (runs H.Tests.apart (narrowDef ++ bytePair 56 ++ retw "v2")).startsWith "stuck"

-- the expected words: byte `i` of `0x0102 ... 20` is `i + 1`; the sign extension of `0xff` from byte 0 is all ones below the top
#guard (runs H.Tests.apart (word (states.getLast!) ++ byteOne 56 ++ retw "v2")).endsWith "25]"
#guard (runs H.Tests.apart (word 255 ++ sextOne 248 ++ retw "v2")) ==
  s!"return {List.replicate 32 255}"

-- The edges of the parameters, run.  The check rewrites `k` a multiple of 8 from 0 to 248 (`evm_byte 31` to `evm_byte 0`) and `k` from 8 to
-- 248 (`evm_signextend 30` to `evm_signextend 0`): the pass's range, which keeps the byte index below 32 and the size operand below 31.
-- Past it the identity holds only where the shift is as large as the word (`shr 256` is 0 as `evm_byte 32` is, `evm_signextend 31` is the
-- identity as `sar 0 (shl 0 x)` is: refused, not wrong); between the multiples of 8 it fails, which is why they are refused.
def byteAny (i : Nat) : String := s!"        v2.i256 = evm_byte {i}.i256 v0;\n"

def sextAny (b : Nat) : String := s!"        v2.i256 = evm_signextend {b}.i256 v0;\n"

#guard states.all fun x => same (word x) (bytePair 256) (byteAny 32)
#guard states.all fun x => same (word x) (bytePair 300) (byteAny 40)
#guard states.all fun x => same (word x) (sextPair 0) (sextAny 31)
#guard states.all fun x => same (word x) (sextPair 0) (sextAny 32)
#guard !states.all fun x => agrees (word x) (bytePair 252) (byteAny 0)
#guard !states.all fun x => agrees (word x) (bytePair 7) (byteAny 31)
#guard !states.all fun x => agrees (word x) (sextPair 252) (sextAny 0)
#guard !states.all fun x => agrees (word x) (mulOne 1) (shlOne 2)
-- a division by 1 is no shift by 0 only in name: the identity holds there, but the pass leaves it, so the check does too
#guard states.all fun x => same (word x) (udivOne 0) (shrBy 0)
#guard !states.all fun x => agrees (word x) (udivOne 3) (shrBy 2)
#guard !states.all fun x => agrees (word x) (umodOne 3) (andOne 4)
-- `sar` and `shl` by different amounts are no sign extension
#guard !states.all fun x => agrees (word x) ("        v1.i256 = shl 192.i256 v0;\n        v2.i256 = sar 200.i256 v1;\n") (sextAny 7)

/-! ## `sar b (sar a x)` and `shr b (shr a x)` -/

def preSar (a b : Nat) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
        v1.i256 = sar {a}.i256 v0;
        v2.i256 = sar {b}.i256 v1;
        v3.i256 = add v2 v2;
        return v3;
}
"

def postSar (c : Nat) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
        v2.i256 = sar {c}.i256 v0;
        v3.i256 = add v2 v2;
        return v3;
}
"

-- the amounts add and saturate at 255
#guard accepts (preSar 192 63) (postSar 255)
#guard accepts (preSar 192 62) (postSar 254)
#guard accepts (preSar 0 0) (postSar 0)
#guard accepts (preSar 100 100) (postSar 200)
#guard accepts (preSar 200 100) (postSar 255)
#guard accepts (preSar 255 255) (postSar 255)
#guard accepts (preSar 0 255) (postSar 255)
-- the wrong sum, an unsaturated sum, an amount of 256 or more
#guard refuses (preSar 192 62) (postSar 255)
#guard refuses (preSar 200 100) (postSar 300)
#guard refuses (preSar 256 1) (postSar 255)
#guard refuses (preSar 1 256) (postSar 255)

def preShr (a b : Nat) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
        v1.i256 = shr {a}.i256 v0;
        v2.i256 = shr {b}.i256 v1;
        v3.i256 = add v2 v2;
        return v3;
}
"

#guard accepts (preShr 192 32) (postSar 224 |>.replace "sar" "shr")
#guard accepts (preShr 0 0) (postSar 0 |>.replace "sar" "shr")
#guard accepts (preShr 128 127) (postSar 255 |>.replace "sar" "shr")
-- a sum of 256 or more is 0, as `shr 256` is, and is not rewritten
#guard refuses (preShr 128 128) (postSar 256 |>.replace "sar" "shr")
#guard refuses (preShr 200 100) (postSar 300 |>.replace "sar" "shr")
-- the temporary also used elsewhere stays (place 35)
#guard accepts ((preShr 192 32).replace "v3.i256 = add v2 v2;" "v3.i256 = add v2 v1;")
  ((postSar 224 |>.replace "sar" "shr").replace "v2.i256 = shr 224.i256 v0;" "v1.i256 = shr 192.i256 v0;\n        v2.i256 = shr 224.i256 v0;"
    |>.replace "v3.i256 = add v2 v2;" "v3.i256 = add v2 v1;")

/-! ## `shl b (shl a x)` -/

def preShl (a b : Nat) (ty : String := "i256") : String := s!"
func private %main(v0.{ty}) -> i256 \{
    block0:
        v1.{ty} = shl {a}.{ty} v0;
        v2.{ty} = shl {b}.{ty} v1;
        v3.i256 = add v2 v2;
        return v3;
}
"

def postShl (c : Nat) : String := (postSar c).replace "sar" "shl"

-- the pair of the corpus (`Blake2F`'s `compress`: `shl 4`, then `shl 5`), the ends of the range
#guard accepts (preShl 4 5) (postShl 9)
#guard accepts (preShl 0 0) (postShl 0)
#guard accepts (preShl 255 0) (postShl 255)
#guard accepts (preShl 0 255) (postShl 255)
#guard accepts (preShl 128 127) (postShl 255)
-- a sum of 256 or more is 0, as `shl 256` is, and is not rewritten (at the width, and beyond it)
#guard refuses (preShl 128 128) (postShl 256)
#guard refuses (preShl 200 100) (postShl 300)
#guard refuses (preShl 255 1) (postShl 256)
-- the wrong sum, the amounts swapped as a difference, a narrow pair
#guard refuses (preShl 4 5) (postShl 10)
#guard refuses (preShl 4 5) (postShl 8)
#guard refuses (preShl 4 5 "i128") (postShl 9)
-- the temporary also used elsewhere stays
#guard accepts ((preShl 4 5).replace "v3.i256 = add v2 v2;" "v3.i256 = add v2 v1;")
  ((postShl 9).replace "v2.i256 = shl 9.i256 v0;" "v1.i256 = shl 4.i256 v0;\n        v2.i256 = shl 9.i256 v0;"
    |>.replace "v3.i256 = add v2 v2;" "v3.i256 = add v2 v1;")
-- a statement between the two that keeps the state: the pair is rewritten (`preMid` below)
#guard accepts (preShl 4 5 |>.replace "v2.i256 = shl 5.i256 v1;" "v8.i256 = add v0 1.i256;\n        v2.i256 = shl 5.i256 v1;")
  ((postShl 9).replace "v2.i256 = shl 9.i256 v0;" "v8.i256 = add v0 1.i256;\n        v2.i256 = shl 9.i256 v0;")
-- a variable amount (no immediate): no rewrite
#guard refuses ((preShl 4 5).replace "shl 5.i256 v1" "shl v0 v1") (postShl 9)

/-! ## A statement between the two of a pair -/

/-- `before`, the first shift `v1 = shl a v0`, `mid`, the second `v2 = shl b v1`. -/
def preMid (op : String) (a b : Nat) (before mid : String) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
{before}        v1.i256 = {op} {a}.i256 v0;
{mid}        v2.i256 = {op} {b}.i256 v1;
        v3.i256 = add v2 v2;
        return v3;
}
"

/-- The same with the second shift read as `op c v0`; the first stays. -/
def postMid (op : String) (a c : Nat) (before mid : String) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
{before}        v1.i256 = {op} {a}.i256 v0;
{mid}        v2.i256 = {op} {c}.i256 v0;
        v3.i256 = add v2 v2;
        return v3;
}
"

def symMid : String := "        v7.i256 = sym_addr $__sonatina_const_words_const_region_2_2;\n"
def addMid : String := "        v8.i256 = add v1 1.i256;\n"

-- the corpus's shape (Blake2F's `compress`): a hoisted `sym_addr` between the two shifts; an arithmetic statement (reading the
-- first shift too); two statements; a pair of `shr`s, and the byte rule, across one
#guard accepts (preMid "shl" 4 5 "" symMid) (postMid "shl" 4 9 "" symMid)
#guard accepts (preMid "shl" 4 5 "" addMid) (postMid "shl" 4 9 "" addMid)
#guard accepts (preMid "shl" 4 5 "" (symMid ++ addMid)) (postMid "shl" 4 9 "" (symMid ++ addMid))
#guard accepts (preMid "shr" 192 32 "" symMid) (postMid "shr" 192 224 "" symMid)
#guard accepts (preMid "sar" 192 63 "" symMid) (postMid "sar" 192 255 "" symMid)
-- the wrong sum across the statement, and the statement removed from the output with the rewrite
#guard refuses (preMid "shl" 4 5 "" symMid) (postMid "shl" 4 10 "" symMid)
#guard refuses (preMid "shl" 4 5 "" symMid) (postMid "shl" 4 9 "" "")
-- a statement that does not keep the state between them: no pair (a call, a store, an allocation, an EVM operation)
def mstoreBefore : String := "        v9.*i256 = alloca i256;\n"
#guard refuses (preMid "shl" 4 5 "" "        v7.i256 = call %g v0;\n") (postMid "shl" 4 9 "" "        v7.i256 = call %g v0;\n")
#guard refuses (preMid "shl" 4 5 mstoreBefore "        mstore v9 v0 i256;\n") (postMid "shl" 4 9 mstoreBefore "        mstore v9 v0 i256;\n")
#guard refuses (preMid "shl" 4 5 "" "        v9.*i256 = alloca i256;\n") (postMid "shl" 4 9 "" "        v9.*i256 = alloca i256;\n")
#guard refuses (preMid "shl" 4 5 mstoreBefore "        v7.i256 = mload v9 i256;\n") (postMid "shl" 4 9 mstoreBefore "        v7.i256 = mload v9 i256;\n")
-- a statement between that binds the shifted value `v1` or the variable `v0` the first shift reads: `nextPrev` keeps no fact (and the
-- function is not in single assignment form: `hPre` refuses it, `duplicateDef`)
def stmtOf (t : Nat) (x : Nat) : HStmt := ⟨[(t, .int 256)], .base (.bin .shl (.imm 256 4) (.var x))⟩
def skipOf (d : Nat) : HStmt := ⟨[(d, .int 256)], .base (.symAddr "s")⟩
#guard nextPrev (some (stmtOf 1 0)) (skipOf 7) == some (stmtOf 1 0)
#guard nextPrev (some (stmtOf 1 0)) (skipOf 1) == some (skipOf 1)
#guard nextPrev (some (stmtOf 1 0)) (skipOf 0) == some (skipOf 0)
#guard nextPrev (some (stmtOf 1 0)) ⟨[(7, .int 256)], .base (.call "g" [])⟩ == some ⟨[(7, .int 256)], .base (.call "g" [])⟩
#guard nextPrev none (skipOf 7) == some (skipOf 7)
-- a shift by an immediate between is itself the first of a pair: it is next
#guard nextPrev (some (stmtOf 1 0)) (stmtOf 7 0) == some (stmtOf 7 0)
#guard nextPrev (some (stmtOf 1 0)) ⟨[(7, .int 256)], .base (.bin .add (.var 0) (.imm 256 1))⟩ == some (stmtOf 1 0)
-- so the first shift is not read across another shift: not rewritten
#guard refuses (preMid "shl" 4 5 "" "        v7.i256 = shl 3.i256 v0;\n") (postMid "shl" 4 9 "" "        v7.i256 = shl 3.i256 v0;\n")
#guard refuses (preMid "shl" 4 5 "" "        v1.i256 = sym_addr $s;\n") (postMid "shl" 4 9 "" "        v1.i256 = sym_addr $s;\n")
#guard (((why (preMid "shl" 4 5 "" "        v1.i256 = sym_addr $s;\n") (postMid "shl" 4 9 "" "        v1.i256 = sym_addr $s;\n")).getD "").splitOn "duplicateDef").length > 1
#guard refuses (preMid "shl" 4 5 "" "        v0.i256 = sym_addr $s;\n") (postMid "shl" 4 9 "" "        v0.i256 = sym_addr $s;\n")
#guard (((why (preMid "shl" 4 5 "" "        v0.i256 = sym_addr $s;\n") (postMid "shl" 4 9 "" "        v0.i256 = sym_addr $s;\n")).getD "").splitOn "duplicateDef").length > 1

def sarPair (a b : Nat) : String :=
  s!"        v1.i256 = sar {a}.i256 v0;\n        v2.i256 = sar {b}.i256 v1;\n"

def sarOne (c : Nat) : String := s!"        v2.i256 = sar {c}.i256 v0;\n"

def shrPair (a b : Nat) : String :=
  s!"        v1.i256 = shr {a}.i256 v0;\n        v2.i256 = shr {b}.i256 v1;\n"

def shrOne (c : Nat) : String := s!"        v2.i256 = shr {c}.i256 v0;\n"

def shlPair (a b : Nat) : String :=
  s!"        v1.i256 = shl {a}.i256 v0;\n        v2.i256 = shl {b}.i256 v1;\n"

-- the words are below `2 ^ 256`: an `i256` immediate is, and so is every value a run binds at a declared type (`EnvFits`)
#guard [(0, 0), (0, 255), (255, 0), (1, 254), (192, 63), (100, 100), (200, 100), (255, 255)].all fun p =>
  states.all fun x => same (word x) (sarPair p.1 p.2) (sarOne (min (p.1 + p.2) 255))
#guard [(0, 0), (0, 255), (255, 0), (192, 32), (128, 127)].all fun p =>
  states.all fun x => same (word x) (shrPair p.1 p.2) (shrOne (p.1 + p.2))
#guard [(192, 63), (255, 255)].all fun p => same ptrDef (sarPair p.1 p.2) (sarOne (min (p.1 + p.2) 255))
#guard [(192, 32), (128, 127)].all fun p => same ptrDef (shrPair p.1 p.2) (shrOne (p.1 + p.2))
#guard [(192, 63), (100, 100)].all fun p => same narrowDef (sarPair p.1 p.2) (sarOne (min (p.1 + p.2) 255))
#guard [(0, 0), (0, 255), (255, 0), (4, 5), (192, 32), (128, 127)].all fun p =>
  states.all fun x => same (word x) (shlPair p.1 p.2) (shlOne (p.1 + p.2))
-- a pointer operand: `shl` of it is the integer of its word, so is the pair, and the sum of the amounts gives the same word
#guard [(4, 5), (192, 32), (128, 127)].all fun p => same ptrDef (shlPair p.1 p.2) (shlOne (p.1 + p.2))
-- a narrow operand: the pair and the single `shl` are stuck alike
#guard [(4, 5), (100, 100)].all fun p => same narrowDef (shlPair p.1 p.2) (shlOne (p.1 + p.2))
-- across a statement that keeps the state: the same word, on words and on a pointer
def shlMid (a b : Nat) : String :=
  s!"        v1.i256 = shl {a}.i256 v0;\n        v7.i256 = add v1 1.i256;\n        v2.i256 = shl {b}.i256 v1;\n"
#guard states.all fun x => same (word x) (shlMid 4 5) (shlOne 9)
#guard same ptrDef (shlMid 4 5) (shlOne 9)
-- `shl` past the word is 0: the unsaturated sum is the same word (not rewritten)
#guard states.all fun x => same (word x) (shlPair 128 128) (shlOne 256)
#guard states.all fun x => same (word x) (shlPair 200 100) (shlOne 300)
-- the wrong sum is no identity (so the check must be, and is, exact about it)
#guard !states.all fun x => agrees (word x) (shlPair 4 5) (shlOne 10)
-- `shr` past the word is 0, and so is `sar` past it the sign word: the unsaturated sum is the same word (not rewritten: the pass writes 255)
#guard states.all fun x => same (word x) (shrPair 128 128) (shrOne 256)
#guard states.all fun x => same (word x) (sarPair 200 100) (sarOne 300)
#guard states.all fun x => same (word x) (sarPair 200 100) (sarOne 255)
#guard (runs H.Tests.apart (word (2 ^ 255) ++ sarPair 192 63 ++ retw "v2")) == s!"return {List.replicate 32 255}"

-- a program that does not parse is a failure of the comparison of two runs (`reads` does the same for the text of a pair)
#guard !agrees "        v0.i256 = add 0.i256 99999999999999999999999999999999999999999999999999999999999999999999999999999999.i256;\n"
  (bytePair 8) (byteOne 8)
#guard !agrees "        v0.i256 = nonsense;\n" (bytePair 8) (byteOne 8)

/-! ## `sar k (shl k x)` of an immediate, and `eq x 0` -/

def preSextImm (x : String) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
        v1.i256 = shl 192.i256 {x};
        v2.i256 = sar 192.i256 v1;
        v3.i256 = add v2 v0;
        return v3;
}
"

def postSextImm (x : String) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
        v2.i256 = evm_signextend 7.i256 {x};
        v3.i256 = add v2 v0;
        return v3;
}
"

#guard accepts (preSextImm "0.i256") (postSextImm "0.i256")
#guard accepts (preSextImm "5.i256") (postSextImm "5.i256")
#guard accepts (preSextImm "-1.i256") (postSextImm "-1.i256")
#guard accepts (preSextImm "v0") (postSextImm "v0")
#guard refuses (preSextImm "5.i256") (postSextImm "6.i256")
-- the shifted operand is the temporary itself: no rewrite
#guard refuses (preSextImm "v1") (postSextImm "v1")

def preEqz (ty : String) (c : String) : String := s!"
func private %main(v0.{ty}) -> i256 \{
    block0:
        v1.i1 = eq v0 {c};
        v2.i256 = zext v1 i256;
        return v2;
}
"

def postEqz (ty : String) : String := s!"
func private %main(v0.{ty}) -> i256 \{
    block0:
        v1.i1 = is_zero v0;
        v2.i256 = zext v1 i256;
        return v2;
}
"

#guard accepts (preEqz "i256" "0.i256") (postEqz "i256")
-- another constant; a value that is not declared `i256` (an `eq` of an `i128` value with `0.i256` is stuck, `is_zero` is not); a
-- pointer (declared `*i256`)
#guard refuses (preEqz "i256" "1.i256") (postEqz "i256")
#guard refuses (preEqz "i128" "0.i256") (postEqz "i128")
#guard refuses (preEqz "i128" "0.i128") (postEqz "i128")
#guard refuses (preEqz "*i256" "0.i256") (postEqz "*i256")

def eqzPair : String := "        v1.i1 = eq v0 0.i256;\n        v2.i256 = zext v1 i256;\n"

def eqzOne : String := "        v1.i1 = is_zero v0;\n        v2.i256 = zext v1 i256;\n"

-- run: the same outcome on words (zero, one, the top bit, all ones) and on a pointer in an `i256`
#guard states.all fun x => same (word x) eqzPair eqzOne
#guard same ptrDef eqzPair eqzOne
-- the rules, at the boundary the declared type guards: `eq` of a narrow value with an `i256` immediate is stuck (the widths differ), `is_zero`
-- of it is not: the rewrite is refused for a value not declared `i256`, and these runs are why
#guard match outcomes narrowDef eqzPair eqzOne with
  | [o1, o2, o3, o4] => o1.startsWith "stuck" && o3.startsWith "stuck" && o2.startsWith "return" && o4.startsWith "return"
  | _ => false
#guard !agrees narrowDef eqzPair eqzOne

/-! ## `shr 248 x` alone is `evm_byte 0 x` -/

def preB0 (k : Nat) (ty : String := "i256") : String := s!"
func private %main(v0.{ty}) -> i256 \{
    block0:
        v2.{ty} = shr {k}.{ty} v0;
        v3.i256 = add v2 v2;
        return v3;
}
"

def postB0 (i : Nat) : String := postByte i

#guard accepts (preB0 248) (postB0 0)
-- another amount, another index, a wrong pair, an amount of 256 or more
#guard refuses (preB0 240) (postB0 0)
#guard refuses (preB0 248) (postB0 1)
#guard refuses (preB0 247) (postB0 0)
#guard refuses (preB0 256) (postB0 0)
#guard refuses (preB0 0) (postB0 0)
-- a narrow value: the checker rewrites only `i256`
#guard refuses (preB0 248 "i128") (postB0 0)
-- the shifted value defined in the function, in a block below the entry, with the result also read elsewhere
def b0Below (op : String) : String := s!"
func private %main(v0.i256) -> i256 \{
    block0:
        v1.i256 = add v0 1.i256;
        jump block1;
    block1:
        v2.i256 = {op};
        v3.i256 = add v2 v1;
        return v3;
}
"

#guard accepts (b0Below "shr 248.i256 v1") (b0Below "evm_byte 0.i256 v1")
#guard refuses (b0Below "shr 248.i256 v1") (b0Below "evm_byte 1.i256 v1")
-- the `shr 248` of a byte pair, kept for another use: it is rewritten too
#guard accepts (preByte 248 |>.replace "v3.i256 = add v2 v2;" "v3.i256 = add v2 v1;")
  ((postByte 0).replace "v2.i256 = evm_byte 0.i256 v0;" "v1.i256 = evm_byte 0.i256 v0;\n        v2.i256 = evm_byte 0.i256 v0;"
    |>.replace "v3.i256 = add v2 v2;" "v3.i256 = add v2 v1;")

-- run: the top byte of a word (the states hold the ends of the range and a byte pattern), of a pointer in an `i256`, and of a narrow value,
-- which is stuck on both sides.  `evm_byte` reads the word modulo `2 ^ 256`, `shr` the word itself: they agree because the values of
-- the program are below `2 ^ 256` (`shr_byte0`: the reader refuses an immediate of `2 ^ 256` or more, and `EnvFits` keeps the values bound).
#guard states.all fun x => same (word x) (shrOne 248) (byteAny 0)
#guard same ptrDef (shrOne 248) (byteAny 0)
#guard same narrowDef (shrOne 248) (byteAny 0)
#guard (runs H.Tests.apart (narrowDef ++ shrOne 248 ++ retw "v2")).startsWith "stuck"
#guard (runs H.Tests.apart (narrowDef ++ byteAny 0 ++ retw "v2")).startsWith "stuck"
-- the words: the top byte of all ones is 255, of `2 ^ 255` is 128, of a small word is 0
#guard (runs H.Tests.apart (word (2 ^ 256 - 1) ++ shrOne 248 ++ retw "v2")) == s!"return {List.replicate 31 0 ++ [255]}"
#guard (runs H.Tests.apart (word (2 ^ 255) ++ shrOne 248 ++ retw "v2")) == s!"return {List.replicate 31 0 ++ [128]}"
#guard (runs H.Tests.apart (word 255 ++ shrOne 248 ++ retw "v2")) == s!"return {List.replicate 32 0}"
-- other amounts are no top byte: `shr 240` of a word with a second byte
#guard !states.all fun x => agrees (word x) (shrOne 240) (byteAny 0)
#guard !states.all fun x => agrees (word x) (shrOne 247) (byteAny 0)

/-! ## `bitcast (bitcast x i256) i1` is `x` -/

def preCast (xty : String) (x : String := "v0") (mid : String := "i256") (outer : String := "i1") : String := s!"
func private %main(v0.{xty}) -> i256 \{
    block0:
        v1.{mid} = bitcast {x} {mid};
        v2.{outer} = bitcast v1 {outer};
        v3.i256 = zext v2 i256;
        return v3;
}
"

def postCast (x : String) : String := s!"
func private %main(v0.i1) -> i256 \{
    block0:
        v3.i256 = zext {x} i256;
        return v3;
}
"

#guard accepts (preCast "i1") (postCast "v0")
-- an `i1` immediate: the alias is the immediate
#guard accepts (preCast "i1" "1.i1") (postCast "1.i1")
#guard accepts (preCast "i1" "0.i1") (postCast "0.i1")
-- another alias, or none
#guard refuses (preCast "i1") (postCast "1.i1")
#guard refuses (preCast "i1") (postCast "v3")
#guard refuses (preCast "i1") (preCast "i1" |>.replace "v3.i256 = zext v2 i256;" "v3.i256 = zext v2 i256;\n        v9.i1 = bitcast v1 i1;")
-- `x` of another width: the round trip keeps the low bit of an `i8` (a value of 2 or more is not `bitcast`-stable), refused
#guard refuses (preCast "i8") ((postCast "v0").replace "v0.i1" "v0.i8")
#guard refuses (preCast "i128") ((postCast "v0").replace "v0.i1" "v0.i128")
-- a pointer is no `i1`: the chain on a `*i256` is the low bit of its address
#guard refuses (preCast "*i256") ((postCast "v0").replace "v0.i1" "v0.*i256")
-- the middle type is not `i256`, or the outer is not `i1`
#guard refuses (preCast "i1" "v0" "i128") (postCast "v0")
#guard refuses (preCast "i1" "v0" "i256" "i8") ((postCast "v0").replace "zext v0 i256" "zext v0 i256")
-- `t` kept for another use: the casts of `u` go, `t` stays
#guard accepts ((preCast "i1").replace "return v3;" "v4.i256 = add v3 v1;\n        return v4;")
  ((postCast "v0").replace "v3.i256 = zext v0 i256;" "v1.i256 = bitcast v0 i256;\n        v3.i256 = zext v0 i256;"
    |>.replace "return v3;" "v4.i256 = add v3 v1;\n        return v4;")
-- the use in a terminator and a phi, in other blocks
def castBlocks (x : String) : String := s!"
func private %main(v0.i1, v5.i256) -> i256 \{
    block0:
        v1.i256 = bitcast v0 i256;
        v2.i1 = bitcast v1 i1;
        br {x} block1 block2;
    block1:
        jump block3;
    block2:
        jump block3;
    block3:
        v4.i1 = phi ({x} block1) ({x} block2);
        v6.i256 = zext v4 i256;
        return v6;
}
"

#guard accepts (castBlocks "v2") (castBlocks "v0" |>.replace "v1.i256 = bitcast v0 i256;\n        v2.i1 = bitcast v1 i1;\n" "")
-- the use of `u` left where `f₂` no longer defines it
#guard refuses (castBlocks "v2") (castBlocks "v2" |>.replace "v1.i256 = bitcast v0 i256;\n        v2.i1 = bitcast v1 i1;\n" "")

-- the round trip, run: on an `i1` it is the identity, on an `i8` it is not
def castPair (xty : String) (n : Nat) : String :=
  s!"        v0.{xty} = trunc {n}.i256 {xty};\n        v1.i256 = bitcast v0 i256;\n        v4.i1 = bitcast v1 i1;\n        v2.i256 = zext v4 i256;\n"

def castOne (xty : String) (n : Nat) : String :=
  s!"        v0.{xty} = trunc {n}.i256 {xty};\n        v2.i256 = zext v0 i256;\n"

#guard [0, 1, 2, 3, 255, 256].all fun n => same "" (castPair "i1" n) (castOne "i1" n)
#guard [0, 1].all fun n => same "" (castPair "i8" n) (castOne "i8" n)
#guard !([0, 1, 2, 3, 255].all fun n => agrees "" (castPair "i8" n) (castOne "i8" n))
#guard !([2, 3].all fun n => agrees "" (castPair "i128" n) (castOne "i128" n))

end Fe.Sonatina.Stage3.Place.ScalarCanon.Tests
