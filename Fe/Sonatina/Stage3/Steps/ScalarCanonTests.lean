import Fe.Sonatina.Stage3.Steps.ScalarCanon
import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.Cfg.AdceHTests
import Fe.Sonatina.H.Tests

/-!
# Tests of the check of `scalar_canonicalize` (`Stage3/Steps/ScalarCanon.lean`, `s3/aggcomb`)

`ScalarCanon.checkFunc` on hand-written pairs in the IR text syntax, then the identities run by H on both sides.

Accepted: `and (shr k x) 255` as `evm_byte` at the ends of its range (`k = 0`, `8`, `56`, `248`); `sar k (shl k x)` as `evm_signextend`
(`k = 8`, `192`, `248`); `mul x 2^j` as `shl j x`, the constant first or second, at `j = 0` and `j = 255`; the shifted temporary
kept when it has another use; the pair in a block below the entry.

Refused (the pass's output differs from what the check rewrites): a shift amount that is no multiple of 8 or is 256 or more; `sar` and
`shl` by different amounts, or by 0; a `mul` by something that is no power of two, by 0, or at a narrow type; a narrow `shr` pair; a
statement between the two of a pair.

Identities: on each state (words at the ends of the range, a byte pattern, a pointer, a narrow integer) the program with the pair and
the program with the rewritten instruction have the same outcome (a returned word, or the same stuck outcome).
-/

namespace Fe.Sonatina.Stage3.Place.ScalarCanon.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests

def why (pre post : String) : Option String :=
  let (s, g, f) := readMod [] pre
  whyFunc s g f (readFn [] post).2

def agree (pre post : String) : Bool :=
  let (s, g, f) := readMod [] pre
  checkFunc s g f (readFn [] post).2 == (why pre post).isNone

def accepts (pre post : String) : Bool :=
  let (s, g, f) := readMod [] pre
  (checkFunc s g f (readFn [] post).2 && agree pre post) ||
    dbgTrace s!"rejected: {repr (why pre post)}" fun _ => false

def refuses (pre post : String) : Bool :=
  let (s, g, f) := readMod [] pre
  (!checkFunc s g f (readFn [] post).2 && agree pre post) || dbgTrace "accepted" fun _ => false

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
-- a statement between the two: no pair
#guard refuses (preByte 56 |>.replace "v2.i256 = and v1 255.i256;" "v8.i256 = add v0 1.i256;\n        v2.i256 = and v1 255.i256;")
  ((postByte 24).replace "v2.i256 = evm_byte 24.i256 v0;" "v8.i256 = add v0 1.i256;\n        v2.i256 = evm_byte 24.i256 v0;")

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
#guard accepts (preMul "mul v0 1.i256") (postMul 0)
-- (`2 ^ 255` is no immediate of the text syntax; `2 ^ 254` is the largest power of two it has)
#guard accepts (preMul "mul v0 28948022309329048855892746252171976963317496166410141009864396001978282409984.i256") (postMul 254)
#guard refuses (preMul "mul v0 0.i256") (postMul 0)
#guard refuses (preMul "mul v0 3.i256") (postMul 1)
#guard refuses (preMul "mul v0 32.i256") (postMul 6)
-- a narrow `mul`
#guard refuses ((preMul "mul v0 32.i128").replace "v2.i256" "v2.i128") (postMul 5)

/-! ## The identities, run -/

open Fe.Sonatina.H.Tests in
def runs (o : Oracle) (body : String) : String := outcome o (prog body)

def retw (v : String) : String := s!"        evm_return_word {v};\n"

/-- The program with `pair` on the value `x` defined by `def'` (`vx`), and with `single` for it, give one outcome. -/
def norm (o : String) : String := if o.startsWith "stuck" then "stuck" else o

def outcomes (xdef : String) (pair single : String) : List String :=
  [runs H.Tests.apart (xdef ++ pair ++ retw "v2"), runs H.Tests.apart (xdef ++ single ++ retw "v2"),
    runs H.Tests.same (xdef ++ pair ++ retw "v2"), runs H.Tests.same (xdef ++ single ++ retw "v2")]

/-- The two programs have the same outcome under both oracles. -/
def agrees (xdef : String) (pair single : String) : Bool :=
  match outcomes xdef pair single with
  | [o1, o2, o3, o4] => norm o1 == norm o2 && norm o3 == norm o4
  | _ => false

def same (xdef : String) (pair single : String) : Bool :=
  agrees xdef pair single || dbgTrace s!"{outcomes xdef pair single}" fun _ => false

def word (n : Nat) : String := s!"        v0.i256 = add 0.i256 {n}.i256;\n"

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

-- a pointer operand: `ptr_to_int` keeps the pointer in an `i256` and the operations compute on its word
def ptrDef : String := "        v9.*i256 = alloca [i256; 4];\n        v0.i256 = ptr_to_int v9 i256;\n"

#guard [0, 8, 56, 248].all fun k => same ptrDef (bytePair k) (byteOne k)
#guard [8, 64, 248].all fun k => same ptrDef (sextPair k) (sextOne k)
#guard [0, 5, 254].all fun j => same ptrDef (mulOne j) (shlOne j)
-- the word of that pointer, where the two oracles put it, is returned
#guard runs H.Tests.same (ptrDef ++ byteOne 0 ++ retw "v2") != ""

-- a narrow operand: the pair and the rewritten instruction are stuck alike (a narrow value is no `i256` operand)
def narrowDef : String := "        v0.i128 = trunc 5.i256 i128;\n"

#guard [8, 56, 248].all fun k => same narrowDef (bytePair k) (byteOne k)
#guard [8, 64, 248].all fun k => same narrowDef (sextPair k) (sextOne k)
#guard [0, 5].all fun j => same narrowDef (mulOne j) (shlOne j)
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
-- `sar` and `shl` by different amounts are no sign extension
#guard !states.all fun x => agrees (word x) ("        v1.i256 = shl 192.i256 v0;\n        v2.i256 = sar 200.i256 v1;\n") (sextAny 7)

end Fe.Sonatina.Stage3.Place.ScalarCanon.Tests
