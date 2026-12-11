import Fe.Sonatina.Stage3.Steps.LsTests

/-!
# Tests of `load_store`'s hop 2b (`LsCover`): overwritten `memzero`s

`LsCover.covOk` on hand-written pairs, and `LoadStore.checkFunc` (`LsTests.accepts`, `lsRefuses`) on the same pairs.

Accepted: the zero-fill of a fresh `evm_malloc` buffer that an `mstore` rewrites before the block returns the buffer; a 64-byte
zero-fill rewritten by two `mstore`s, the second through `ptr_to_int` and `add`; a `memzero` of no bytes; a zero-fill rewritten by a
kept `memzero` of an immediate length; a zero-fill rewritten by an `mstore` of an `i8` or an `i1` (32 bytes, as of any value
type); an `mstore` rewritten by a later one; a zero-fill rewritten by an `evm_mcopy` from another allocation; a zero-fill no run
reads before an `evm_revert_word`; a zero-fill rewritten in the next block; two zero-fills, of two buffers, rewritten on one
branch and discharged by an `evm_revert` of no bytes on the other; a second `memzero` removed inside the first one's window; a
zero-fill open across a loop whose body removes another, rewritten after the loop; a zero-fill carried over both arms of a
branch and rewritten at the join.

Rejected by `covOk`, one per condition: an exit that reads the bytes (`memzero v1 32; evm_return v1 32`, `mstore v1 7;
evm_revert v1 32`); a load of the bytes before they are rewritten, in the block or in the next one; a load of another root while
the window is open; a call; an `evm_*` instruction (a `keccak256` or an `evm_log0` of the buffer); the block's end (an
`evm_return`, a `return`) before every byte is rewritten; a part never rewritten; a rewrite by a `memzero` of a variable length;
a store through a pointer of unknown offset; a removed `memzero` of a variable length; a removed `mstore` that nothing rewrites,
of a value not of its type, or at an immediate address; an `evm_mcopy` from the same root (over the pending bytes or beside
them), from a parameter, from a loaded pointer, to a destination the window does not know, or of a variable length.
`LoadStore.checkFunc` rejects each of these pairs too.  Rejected by `covWith` with given claims: a loop's back edge carrying
bytes the header's claim lacks; a claim missing some of the bytes its predecessor carries; a claim that knows a value the window
carried to it does not; a claim whose root is not in scope at its block.
-/

namespace Fe.Sonatina.Stage3.Place.LsCoverTests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests Fe.Sonatina.Stage3.Place


def cov (pre post : String) : Bool :=
  let (s, _, f) := readMod [] pre
  LsCover.covOk s f (readFn [] post).2

/-- The input `pre`'s body is `body`, the output the same without the line `drop`. -/
def fn (body : String) : String := s!"
func private %f(v0.i256, v9.*i8) \{
    block0:
        v1.*i8 = evm_malloc 64.i256;
{body}}
"

def without (drop body : String) : String := body.replace drop ""

def zero32 : String := "        memzero v1 32.i256;\n"
def zero64 : String := "        memzero v1 64.i256;\n"

/-! ## Accepted -/

/-- The zero-fill of a fresh buffer, rewritten before the buffer is returned. -/
def okRet : String := zero32 ++ "        mstore v1 v0 i256;\n        evm_return v1 32.i256;\n"
#guard cov (fn okRet) (fn (without zero32 okRet))
#guard LsTests.accepts [] (fn okRet) (fn (without zero32 okRet))
-- nothing removed
#guard cov (fn okRet) (fn okRet)

/-- 64 bytes, rewritten at offsets 0 and 32, the second through a cast and an `add`. -/
def okTwo : String := zero64 ++ "        v2.i256 = ptr_to_int v1 i256;
        v3.i256 = add v2 32.i256;
        mstore v1 v0 i256;
        mstore v3 v0 i256;
        evm_return v1 64.i256;\n"
#guard cov (fn okTwo) (fn (without zero64 okTwo))
#guard LsTests.accepts [] (fn okTwo) (fn (without zero64 okTwo))
-- the `add` with the immediate first
#guard cov (fn (okTwo.replace "add v2 32.i256" "add 32.i256 v2")) (fn (without zero64 (okTwo.replace "add v2 32.i256" "add 32.i256 v2")))

/-- A `memzero` of no bytes. -/
def okNone : String := "        memzero v1 0.i256;\n        evm_return v1 32.i256;\n"
#guard cov (fn okNone) (fn (without "        memzero v1 0.i256;\n" okNone))
#guard LsTests.accepts [] (fn okNone) (fn (without "        memzero v1 0.i256;\n" okNone))

/-- Rewritten by a kept `memzero` of an immediate length. -/
def okZeroPost : String := "        memzero v1 32.i256;\n        mstore v1 v0 i256;\n        evm_return v1 32.i256;\n"
#guard cov (fn (zero32 ++ okZeroPost)) (fn okZeroPost)
#guard LsTests.accepts [] (fn (zero32 ++ okZeroPost)) (fn okZeroPost)

/-- An `mstore` of a narrow type rewrites 32 bytes too: H writes the 32 big-endian bytes of the zero-extended value whatever the
    value type (`Val.cells`, `H.cells_length`), as Sonatina's EVM layout gives every scalar 32 bytes. -/
def okI8 : String := zero32 ++ "        mstore v1 1.i8 i8;\n        evm_return v1 32.i256;\n"
#guard cov (fn okI8) (fn (without zero32 okI8))
#guard LsTests.accepts [] (fn okI8) (fn (without zero32 okI8))
def okI1 : String := zero32 ++ "        mstore v1 1.i1 i1;\n        evm_return v1 32.i256;\n"
#guard cov (fn okI1) (fn (without zero32 okI1))
#guard LsTests.accepts [] (fn okI1) (fn (without zero32 okI1))

/-- A removed `mstore`, its 32 bytes rewritten by a later one before the block returns them. -/
def okStore : String := "        mstore v1 v0 i256;\n        mstore v1 1.i256 i256;\n        evm_return v1 32.i256;\n"
#guard cov (fn okStore) (fn (without "        mstore v1 v0 i256;\n" okStore))
#guard LsTests.accepts [] (fn okStore) (fn (without "        mstore v1 v0 i256;\n" okStore))

/-- An `evm_mcopy` from another allocation rewrites the zero-fill: it reads another root's block. -/
def copyPre : String := "        v2.*i8 = evm_malloc 32.i256;\n        mstore v2 v0 i256;\n" ++ zero32
def okCopy : String := copyPre ++ "        evm_mcopy v1 v2 32.i256;\n        evm_return v1 32.i256;\n"
#guard cov (fn okCopy) (fn (without zero32 okCopy))
#guard LsTests.accepts [] (fn okCopy) (fn (without zero32 okCopy))

/-- A zero-fill no run reads before an exit that reads no memory (a `BytesViewBounds`-like revert). -/
def okHalt : String := zero32 ++ "        evm_revert_word 1313373041.i256 50.i256;\n"
#guard cov (fn okHalt) (fn (without zero32 okHalt))
#guard LsTests.accepts [] (fn okHalt) (fn (without zero32 okHalt))

/-- Rewritten in the next block. -/
def okNext : String := zero32 ++ "        jump block1;\n    block1:\n        mstore v1 v0 i256;\n        evm_return v1 32.i256;\n"
#guard cov (fn okNext) (fn (without zero32 okNext))
#guard LsTests.accepts [] (fn okNext) (fn (without zero32 okNext))
-- rewritten before the `jump`
#guard cov (fn (zero32 ++ "        mstore v1 v0 i256;\n        jump block1;\n    block1:\n        evm_return v1 32.i256;\n"))
  (fn "        mstore v1 v0 i256;\n        jump block1;\n    block1:\n        evm_return v1 32.i256;\n")

def zero2 : String := "        memzero v2 32.i256;\n"
/-- Two buffers zero-filled (a `Decoder`-like pair of windows): rewritten on one branch, an `evm_revert` of no bytes on the
    other. -/
def okTwoBufs : String := "        v2.*i8 = evm_malloc 32.i256;\n" ++ zero32 ++ zero2 ++ "        br v0 block1 block2;
    block1:
        mstore v1 v0 i256;
        mstore v2 v0 i256;
        evm_return v1 32.i256;
    block2:
        evm_revert v1 0.i256;\n"
#guard cov (fn okTwoBufs) (fn (without zero2 (without zero32 okTwoBufs)))
#guard LsTests.accepts [] (fn okTwoBufs) (fn (without zero2 (without zero32 okTwoBufs)))

def zero9 : String := "        memzero v9 32.i256;\n"
/-- A second `memzero` removed inside the first one's window: each opens its own. -/
def okInner : String := zero32 ++ zero9 ++ "        mstore v1 v0 i256;\n        mstore v9 v0 i256;\n        evm_return v1 32.i256;\n"
#guard cov (fn okInner) (fn (without zero9 (without zero32 okInner)))
#guard LsTests.accepts [] (fn okInner) (fn (without zero9 (without zero32 okInner)))
-- only the first removed
#guard cov (fn okInner) (fn (without zero32 okInner))

/-- A zero-fill whose bytes `[32, 64)` stay pending across a loop, whose body removes a `memzero` of `[0, 32)`: the header claims
    both, and the block after the loop rewrites them. -/
def loopPre : String := zero64 ++ "        mstore v1 v0 i256;
        jump block1;
    block1:
" ++ zero32 ++ "        br v0 block1 block2;
    block2:
        v4.i256 = ptr_to_int v1 i256;
        v5.i256 = add v4 32.i256;
        mstore v5 v0 i256;
        mstore v1 v0 i256;
        evm_return v1 64.i256;\n"
def loopPost : String := without zero32 (without zero64 loopPre)
#guard cov (fn loopPre) (fn loopPost)
#guard LsTests.accepts [] (fn loopPre) (fn loopPost)

/-! ## Rejected, one per condition -/

/-- `checkFunc` refuses the pair, and `whyFunc` gives a reason. -/
def lsRefuses (pre post : String) : Bool :=
  let (s, g, f) := readMod [] pre
  !LoadStore.checkFunc s g f (readFn [] post).2 && (LoadStore.whyFunc s g f (readFn [] post).2).isSome

/-- `covOk` and `checkFunc` both refuse `body` without `drop`. -/
def refused (drop body : String) : Bool :=
  !cov (fn body) (fn (without drop body)) && lsRefuses (fn body) (fn (without drop body))

-- an exit that reads the bytes before they are rewritten: `memzero v1 32; evm_return v1 32`, `mstore v1 7; evm_revert v1 32`
#guard refused zero32 (zero32 ++ "        evm_return v1 32.i256;\n")
#guard refused "        mstore v1 7.i256 i256;\n" ("        mstore v1 7.i256 i256;\n        evm_revert v1 32.i256;\n")
-- a load of the bytes before they are rewritten
#guard refused zero32 (zero32 ++ "        v2.i256 = mload v1 i256;\n        mstore v1 v0 i256;\n        evm_return v1 32.i256;\n")
-- a load of another root while the window is open
#guard refused zero32 (copyPre ++ "        v3.i256 = mload v2 i256;\n        mstore v1 v0 i256;\n        evm_return v1 32.i256;\n")
-- a call
#guard refused zero32 (zero32 ++ "        call %g v1;\n        mstore v1 v0 i256;\n        evm_return v1 32.i256;\n")
-- an `evm_*` instruction
#guard refused zero32
  (zero32 ++ "        v2.i256 = evm_keccak256 v1 32.i256;\n        mstore v1 v0 i256;\n        evm_return v1 32.i256;\n")
-- the block ends (an `evm_return` of all 64 bytes) with 32 of them not rewritten
#guard refused zero64 (zero64 ++ "        mstore v1 v0 i256;\n        evm_return v1 64.i256;\n")
-- the next block loads the bytes before it rewrites them
#guard refused zero32 (zero32 ++ "        jump block1;\n    block1:\n        v2.i256 = mload v1 i256;\n        mstore v1 v0 i256;
        evm_return v1 32.i256;\n")
-- an `evm_log0` of the buffer
#guard refused zero32 (zero32 ++ "        evm_log0 v1 32.i256;\n        mstore v1 v0 i256;\n        evm_return v1 32.i256;\n")
-- a `return` with the bytes pending
#guard refused zero32 (zero32 ++ "        return;\n")
-- the stores rewrite [0, 32) and [16, 48) of 64 bytes
#guard refused zero64 (zero64 ++ "        v2.i256 = ptr_to_int v1 i256;
        v3.i256 = add v2 16.i256;
        mstore v1 v0 i256;
        mstore v3 v0 i256;
        evm_return v1 64.i256;\n")
-- a `memzero` of a variable length rewrites nothing the check counts
#guard refused zero32 (zero32 ++ "        memzero v1 v0;\n        evm_return v1 32.i256;\n")
-- a store through a pointer of unknown offset
#guard refused zero32 (zero32 ++ "        mstore v9 v0 i256;\n        evm_return v1 32.i256;\n")
-- a removed `memzero` of a variable length
#guard refused "        memzero v1 v0;\n" ("        memzero v1 v0;\n        mstore v1 v0 i256;\n        evm_return v1 32.i256;\n")
-- the controls: the same statements after the rewrite, or only the first `memzero` removed, are accepted
#guard cov (fn (zero32 ++ "        mstore v1 v0 i256;\n        v2.i256 = mload v1 i256;\n        evm_return v1 32.i256;\n"))
  (fn "        mstore v1 v0 i256;\n        v2.i256 = mload v1 i256;\n        evm_return v1 32.i256;\n")
#guard cov (fn (zero32 ++ "        mstore v1 v0 i256;\n        call %g v1;\n        evm_return v1 32.i256;\n"))
  (fn "        mstore v1 v0 i256;\n        call %g v1;\n        evm_return v1 32.i256;\n")
#guard cov (fn (zero32 ++ "        mstore v1 v0 i256;\n        v2.i256 = evm_keccak256 v1 32.i256;\n        evm_return v1 32.i256;\n"))
  (fn "        mstore v1 v0 i256;\n        v2.i256 = evm_keccak256 v1 32.i256;\n        evm_return v1 32.i256;\n")
#guard cov (fn (zero32 ++ "        mstore v1 v0 i256;\n        evm_log0 v1 32.i256;\n        evm_return v1 32.i256;\n"))
  (fn "        mstore v1 v0 i256;\n        evm_log0 v1 32.i256;\n        evm_return v1 32.i256;\n")
#guard cov (fn (zero32 ++ "        mstore v1 v0 i256;\n        jump block1;\n    block1:\n        v2.i256 = mload v1 i256;
        evm_return v1 32.i256;\n"))
  (fn "        mstore v1 v0 i256;\n        jump block1;\n    block1:\n        v2.i256 = mload v1 i256;\n        evm_return v1 32.i256;\n")
-- a removed `mstore` that nothing rewrites before the return
#guard !cov (fn okRet) (fn (without "        mstore v1 v0 i256;\n" okRet))
-- a removed `mstore` whose value is not of its type (an `i256` stored as `i8`), or whose address is an immediate
def mst (store : String) : String := store ++ "        mstore v1 1.i256 i256;\n        evm_return v1 32.i256;\n"
#guard refused "        mstore v1 v0 i8;\n" (mst "        mstore v1 v0 i8;\n")
#guard refused "        mstore 64.i256 v0 i256;\n" (mst "        mstore 64.i256 v0 i256;\n")
-- an `evm_mcopy` from the same root, over the pending bytes `[32, 64)` or beside the pending `[0, 32)`
def sameRoot (zero : String) : String := zero ++ "        v3.i256 = ptr_to_int v1 i256;
        v4.i256 = add v3 32.i256;
        evm_mcopy v1 v4 32.i256;
        mstore v4 v0 i256;
        evm_return v1 64.i256;\n"
#guard refused zero64 (sameRoot zero64)
#guard refused zero32 (sameRoot zero32)
-- from a parameter, or from a loaded pointer: not root-derived
#guard refused zero32 (zero32 ++ "        evm_mcopy v1 v9 32.i256;\n        evm_return v1 32.i256;\n")
#guard refused zero32
  ("        v3.*i8 = mload v9 *i8;\n" ++ zero32 ++ "        evm_mcopy v1 v3 32.i256;\n        evm_return v1 32.i256;\n")
-- to a destination the window does not know, or of a variable length
#guard refused zero32
  (copyPre ++ "        evm_mcopy v2 v2 32.i256;\n        mstore v1 v0 i256;\n        evm_return v1 32.i256;\n")
#guard refused zero32 (copyPre ++ "        evm_mcopy v1 v2 v0;\n        mstore v1 v0 i256;\n        evm_return v1 32.i256;\n")
-- the controls: the copies after the rewrite are accepted
#guard cov (fn (zero32 ++ "        mstore v1 v0 i256;\n        evm_mcopy v1 v9 32.i256;\n        evm_return v1 32.i256;\n"))
  (fn "        mstore v1 v0 i256;\n        evm_mcopy v1 v9 32.i256;\n        evm_return v1 32.i256;\n")

/-! ## The edge check, with given claims -/

/-- `covWith` of the claims `R`. -/
def covR (R : LsCover.Claims) (pre post : String) : Bool :=
  let (s, _, f) := readMod [] pre
  LsCover.covWith s f (readFn [] post).2 R

-- the loop, with the header claiming `[32, 64)` and `[0, 32)`: accepted
#guard covR [(1, [([(1, 0)], [(32, 64), (0, 32)])]), (2, [([(1, 0)], [(32, 64), (0, 32)])])] (fn loopPre) (fn loopPost)
-- the header claiming only `[32, 64)`, which the entry edge carries: the back edge carries `[0, 32)` too
#guard !covR [(1, [([(1, 0)], [(32, 64)])]), (2, [([(1, 0)], [(32, 64), (0, 32)])])] (fn loopPre) (fn loopPost)
-- the next block claiming the bytes, and that `v9` points at them, which the window carried to it does not know
#guard covR [(1, [([(1, 0)], [(0, 32)])])] (fn okNext) (fn (without zero32 okNext))
#guard !covR [(1, [([(1, 0), (9, 0)], [(0, 32)])])] (fn okNext) (fn (without zero32 okNext))
-- the next block claiming only `[0, 16)` of the bytes its predecessor carries to it
#guard !covR [(1, [([(1, 0)], [(0, 16)])])] (fn okNext) (fn (without zero32 okNext))

/-- A window carried over both arms of a branch to their join. -/
def diamond : String := zero32 ++ "        br v0 block1 block2;
    block1:
        v7.*i8 = evm_malloc 32.i256;
        jump block3;
    block2:
        jump block3;
    block3:
        mstore v1 v0 i256;
        evm_return v1 32.i256;\n"
/-- The window of `v1`'s bytes `[0, 32)`, as a claim. -/
def win1 : List LsCover.Win := [([(1, 0)], [(0, 32)])]
#guard cov (fn diamond) (fn (without zero32 diamond))
#guard LsTests.accepts [] (fn diamond) (fn (without zero32 diamond))
#guard covR [(1, win1), (2, win1), (3, win1)] (fn diamond) (fn (without zero32 diamond))
-- the join claiming a window whose root `v7` is not in scope there (its block does not dominate the join), which the windows
-- carried to it do not know
#guard !covR [(1, win1), (2, win1), (3, [([(7, 0)], [(0, 32)])])] (fn diamond) (fn (without zero32 diamond))

end Fe.Sonatina.Stage3.Place.LsCoverTests
