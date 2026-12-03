import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Stage3.Place.Fixture

/-!
# Tests of `Sidecar.embedsGlobals`

At the interpreter: FeConstant's sidecar as corpus v18 writes it at `-O0`
(`Tests/FeConstant.O0.sidecar.json`), which has no global, with a global declared by a text in a
section's module, its bytes after the section's bytecode, and its symbol in both symbol tables.
Each mutant is rejected for the one reason it has, next to the twin that is accepted:

- a data byte flipped, the symbol's offset moved, its size changed;
- the initializer changed in the text, the global's type changed;
- a `$sym` with no declaration;
- a range past the end of the code, and one before the code size;
- an `i1` global with a symbol (it has no encoding here), and one of `i8`, which has;
- an empty array of a type with no encoding (`[*i8; 0]`, `[unit; 0]`, a struct with such a field),
  which Sonatina refuses as it does a non-empty one, next to `[i8; 0]` and `[@s; 0]`, which pass;
- a symbol twice, one entry wrong (every entry is checked, not the first);
- a section with no lowering (no code size);
- the same in the init section.

Accepted too: a declared global with no symbol (not emitted), two globals whose bytes overlap
(Sonatina merges its synthetic `__sonatina_const_words_*` globals), a struct and an array of
structs, the empty global, and one repeated at two offsets.
-/

namespace Fe.Sonatina.Stage3.Place.GlobalsTests

open Lean Fe.Sonatina Fe.Sonatina.H

def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def fixture : String := "Fe/Sonatina/Stage3/Place/Tests/FeConstant.O0.sidecar.json"

/-- The fixture's sidecar and handover object. -/
def load : IO (Sidecar × H.Object) := do
  let text ← IO.FS.readFile fixture
  match Parse.parseSidecar text, H.Parse.objectOfSidecar text with
  | .ok s, .ok h => pure (s, h)
  | .error e, _ | _, .error e => fail e

def setSection (s : Sidecar) (sec : String) (f : CodeSection → CodeSection) : Sidecar :=
  { s with sections := s.sections.map fun c => if c.name == sec then f c else c }

def setH (h : H.Object) (sec : String) (f : HSection → HSection) : H.Object :=
  if sec == "init" then { h with init := f h.init } else { h with runtime := f h.runtime }

/-- A section's module text: its declarations, then a function. -/
def modText (decls : List String) : String :=
  "\n".intercalate (["target = \"evm-ethereum-osaka\""] ++ decls ++
    ["func private %main() {\n    block0:\n        evm_stop;\n}\n"])

/-- What `k` says of the fixture with the declarations `decls` in section `sec`'s
    module, `data` after the section's bytecode, and these entries `(symbol, offset past the
    bytecode, size)` in both symbol tables.  `tweak n` edits the sidecar, `n` being the length of
    the bytecode. -/
def verdictWith (k : Sidecar → H.Object → Bool) (sec : String) (decls : List String)
    (data : List UInt8) (syms : List (String × Nat × Nat))
    (tweak : Nat → Sidecar → Sidecar := fun _ s => s) : IO Bool := do
  let (s, h) ← load
  let some c := s.section? sec | fail s!"no section {sec}"
  let n := c.bytecode.size
  let some l := c.lowering | fail "no lowering"
  unless l.codeSize ≤ n do fail "the fixture's code size is past its bytecode"
  let m ← match H.Parse.parseSectionModule (modText decls) with
    | .ok m => pure m
    | .error e => fail s!"{decls}: {e}"
  let tbl := syms.map fun (name, rel, size) => (name, n + rel, size)
  let s' := tweak n <| setSection s sec fun c =>
    { c with bytecode := c.bytecode ++ ⟨data.toArray⟩, symbols := c.symbols ++ tbl }
  let h' := setH h sec fun hs =>
    { hs with module := { hs.module with structs := hs.module.structs ++ m.structs,
                                         globals := m.globals },
              symbols := hs.symbols ++ tbl }
  return k s' h'

/-- What `embedsGlobals` says of the same. -/
def verdict (sec : String) (decls : List String) (data : List UInt8)
    (syms : List (String × Nat × Nat)) (tweak : Nat → Sidecar → Sidecar := fun _ s => s) :
    IO Bool :=
  verdictWith (fun s h => s.embedsGlobals h) sec decls data syms tweak

def expect (what : String) (want : Bool) (got : IO Bool) : IO Unit := do
  if (← got) != want then fail s!"{what}: {if want then "rejected" else "accepted"}"

/-- Each case in each of the two sections. -/
def eachSec (what : String) (want : Bool) (f : String → IO Bool) : IO Unit := do
  for sec in ["runtime", "init"] do expect s!"{what} ({sec})" want (f sec)

def g16 : String := "global private const [i16; 3] $g = [-2, 258, 0];"
/-- The bytes of `g16`, and four bytes after them. -/
def d16 : List UInt8 := [0xff, 0xfe, 0x01, 0x02, 0x00, 0x00, 0x11, 0x11, 0x11, 0x11]

-- The fixture has no global, and its symbols (functions, the embed, `.`) are not globals.
#eval show IO Unit from do
  let (s, h) ← load
  unless s.embedsGlobals h do fail "the fixture is rejected"

-- A global that passes, in each section; its twins that pass.
#eval show IO Unit from do
  eachSec "a global" true fun sec => verdict sec [g16] d16 [("$g", 0, 6)]
  -- not emitted: no symbol
  eachSec "no symbol" true fun sec => verdict sec [g16] d16 []
  eachSec "no data" true fun sec => verdict sec [g16] [] []
  -- the empty global, at the end of the data and at its start
  eachSec "empty array" true fun sec =>
    verdict sec ["global private const [i8; 0] $e = [];"] d16 [("$e", 10, 0)]
  eachSec "empty array at the start" true fun sec =>
    verdict sec ["global private const [i8; 0] $e = [];"] d16 [("$e", 0, 0)]
  -- two globals whose bytes overlap
  eachSec "overlap" true fun sec =>
    verdict sec [g16, "global private const [i8; 2] $h = [1, 2];"] d16 [("$g", 0, 6), ("$h", 2, 2)]
  eachSec "the same global at two offsets" true fun sec =>
    verdict sec [g16] (d16.take 6 ++ d16.take 6) [("$g", 0, 6), ("$g", 6, 6)]
  -- a struct, a struct in an array, nested arrays
  eachSec "a struct" true fun sec =>
    verdict sec ["type @gs = {i8, i16};", "global private const @gs $s = {17, 8755};"]
      [0x11, 0x22, 0x33] [("$s", 0, 3)]
  eachSec "an array of structs" true fun sec =>
    verdict sec ["type @gs = {i8, i16};", "global private const [@gs; 2] $s = [{1, 2}, {3, -1}];"]
      [1, 0, 2, 3, 0xff, 0xff] [("$s", 0, 6)]
  eachSec "nested arrays" true fun sec =>
    verdict sec ["global private const [[i32; 2]; 2] $n = [[1, 2], [3, -4]];"]
      [0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0xff, 0xff, 0xff, 0xfc] [("$n", 0, 16)]
  eachSec "i8 where i1 is refused" true fun sec =>
    verdict sec ["global private const [i8; 2] $g = [0, 1];"] [0, 1] [("$g", 0, 2)]

-- A data byte flipped, in each byte; the symbol's offset moved; the size changed.
#eval show IO Unit from do
  for i in [0, 1, 2, 3, 4, 5] do
    eachSec s!"byte {i} flipped" false fun sec =>
      verdict sec [g16] (d16.set i (d16[i]! ^^^ 1)) [("$g", 0, 6)]
  eachSec "offset moved by 1" false fun sec => verdict sec [g16] d16 [("$g", 1, 6)]
  eachSec "offset moved by 4" false fun sec => verdict sec [g16] d16 [("$g", 4, 6)]
  eachSec "size 5" false fun sec => verdict sec [g16] d16 [("$g", 0, 5)]
  eachSec "size 7" false fun sec => verdict sec [g16] d16 [("$g", 0, 7)]
  eachSec "size 0" false fun sec => verdict sec [g16] d16 [("$g", 0, 0)]

-- The initializer changed in the text (the bytes are the old ones), and the type.
#eval show IO Unit from do
  eachSec "initializer: 258 to 259" false fun sec =>
    verdict sec ["global private const [i16; 3] $g = [-2, 259, 0];"] d16 [("$g", 0, 6)]
  eachSec "initializer: -2 to -1" false fun sec =>
    verdict sec ["global private const [i16; 3] $g = [-1, 258, 0];"] d16 [("$g", 0, 6)]
  eachSec "initializer: order" false fun sec =>
    verdict sec ["global private const [i16; 3] $g = [258, -2, 0];"] d16 [("$g", 0, 6)]
  -- `i32` has the same leaves and 12 bytes, not the symbol's 6
  eachSec "type: i32" false fun sec =>
    verdict sec ["global private const [i32; 3] $g = [-2, 258, 0];"] d16 [("$g", 0, 6)]
  eachSec "type: i8 of the symbol's size, other bytes" false fun sec =>
    verdict sec ["global private const [i8; 6] $g = [-1, -2, 1, 2, 0, 1];"] d16 [("$g", 0, 6)]
  -- the same six bytes as `[i8; 6]` are the bytes of `g16`, which is not a fault
  eachSec "type: i8 with the same bytes" true fun sec =>
    verdict sec ["global private const [i8; 6] $g = [-1, -2, 1, 2, 0, 0];"] d16 [("$g", 0, 6)]

-- A symbol with no declaration; a declaration of another name.
#eval show IO Unit from do
  eachSec "$sym with no declaration" false fun sec =>
    verdict sec [g16] d16 [("$g", 0, 6), ("$h", 0, 6)]
  eachSec "$sym with no declaration at all" false fun sec => verdict sec [] d16 [("$g", 0, 6)]
  eachSec "another name declared" false fun sec =>
    verdict sec ["global private const [i16; 3] $h = [-2, 258, 0];"] d16 [("$g", 0, 6)]

-- A range past the end of the code: the data cut short; the empty global past it, and at its end.
#eval show IO Unit from do
  eachSec "range past the end" false fun sec => verdict sec [g16] (d16.take 5) [("$g", 0, 6)]
  eachSec "range past the end by one" false fun sec => verdict sec [g16] (d16.take 6) [("$g", 1, 6)]
  eachSec "empty global past the end" false fun sec =>
    verdict sec ["global private const [i8; 0] $e = [];"] d16 [("$e", 11, 0)]
  eachSec "empty global far past the end" false fun sec =>
    verdict sec ["global private const [i8; 0] $e = [];"] d16 [("$e", 1000, 0)]
  eachSec "range at the end" true fun sec => verdict sec [g16] (d16.take 6) [("$g", 0, 6)]

-- The code size: the data starts at or after it (Sonatina's `check_record`).
#eval show IO Unit from do
  let codeSizeAt (k : Nat → Nat) (sec : String) : Nat → Sidecar → Sidecar := fun n s =>
    setSection s sec fun c => { c with lowering := c.lowering.map fun l => { l with codeSize := k n } }
  eachSec "code size at the data" true fun sec =>
    verdict sec [g16] d16 [("$g", 0, 6)] (codeSizeAt (· + 0) sec)
  eachSec "code size one past the data" false fun sec =>
    verdict sec [g16] d16 [("$g", 0, 6)] (codeSizeAt (· + 1) sec)
  eachSec "data inside the code" false fun sec =>
    verdict sec [g16] d16 [("$g", 0, 6)] (codeSizeAt (· + 4) sec)
  eachSec "code size past the data, and no symbol" true fun sec =>
    verdict sec [g16] d16 [] (codeSizeAt (· + 4) sec)

-- `i1` has no encoding here; `i8` has.
#eval show IO Unit from do
  eachSec "i1 global with a symbol" false fun sec =>
    verdict sec ["global private const [i1; 2] $g = [0, 1];"] [0, 1] [("$g", 0, 2)]
  eachSec "i1 global with a symbol, 0xff" false fun sec =>
    verdict sec ["global private const [i1; 2] $g = [0, 1];"] [0, 0xff] [("$g", 0, 2)]
  eachSec "i1 in a struct with a symbol" false fun sec =>
    verdict sec ["type @b = {i8, i1};", "global private const @b $g = {1, 1};"] [1, 1] [("$g", 0, 2)]
  eachSec "i1 global with no symbol" true fun sec =>
    verdict sec ["global private const [i1; 2] $g = [0, 1];"] [0, 1] []

-- An empty array of a type with no encoding is refused as a non-empty one is (Sonatina computes the
-- element's encoded size whatever the length), with a symbol anywhere in the data; with no symbol it
-- is not emitted, and not checked.  `[i8; 0]` and an empty array of a struct that has an encoding
-- pass.
#eval show IO Unit from do
  for ty in ["*i8", "unit", "objref<i256>", "constref<i256>", "i1", "[unit; 2]", "[*i8; 0]"] do
    for rel in [0, 6, 10] do
      eachSec s!"[{ty}; 0] at {rel}" false fun sec =>
        verdict sec [s!"global private const [{ty}; 0] $e = [];"] d16 [("$e", rel, 0)]
    eachSec s!"[{ty}; 0] with no symbol" true fun sec =>
      verdict sec [s!"global private const [{ty}; 0] $e = [];"] d16 []
  for (decls, ty) in [(["type @p = {i8, *i8};"], "@p"), (["type @p = {i8, [unit; 0]};"], "@p"),
      (["type @q = {*i8};", "type @p = {@q};"], "@p")] do
    eachSec s!"[{ty}; 0] of {decls}" false fun sec =>
      verdict sec (decls ++ [s!"global private const [{ty}; 0] $e = [];"]) d16 [("$e", 10, 0)]
  for (decls, ty) in [([], "i8"), ([], "i256"), (["type @s = {i8, i16};"], "@s"),
      (["type @q = {i8};", "type @p = {@q, [i16; 0]};"], "@p")] do
    eachSec s!"[{ty}; 0] of {decls}, accepted" true fun sec =>
      verdict sec (decls ++ [s!"global private const [{ty}; 0] $e = [];"]) d16 [("$e", 10, 0)]

-- Every entry of the table is checked, not the first for the name.
#eval show IO Unit from do
  eachSec "a symbol twice, both right" true fun sec =>
    verdict sec [g16] (d16.take 6 ++ d16.take 6) [("$g", 0, 6), ("$g", 6, 6)]
  eachSec "a symbol twice, the second wrong" false fun sec =>
    verdict sec [g16] (d16.take 6 ++ d16.take 6) [("$g", 0, 6), ("$g", 7, 6)]
  eachSec "a symbol twice, the first wrong" false fun sec =>
    verdict sec [g16] (d16.take 6 ++ d16.take 6) [("$g", 1, 6), ("$g", 6, 6)]

-- No lowering, no code size.
#eval show IO Unit from do
  let (s, h) ← load
  for sec in ["runtime", "init"] do
    let s' := setSection s sec fun c => { c with lowering := none }
    if s'.embedsGlobals h then fail s!"no lowering ({sec}): accepted"

-- A global the other section declares is not checked against this one's code: each section against
-- its own bytes.
#eval show IO Unit from do
  let (s, h) ← load
  let m ← match H.Parse.parseSectionModule (modText [g16]) with
    | .ok m => pure m
    | .error e => fail e
  let n := (s.code "runtime").size
  let tbl := [("$g", n, 6)]
  -- the global and its symbol in the runtime section, its bytes in the init section's code
  let s' := setSection s "init" fun c => { c with bytecode := c.bytecode ++ ⟨d16.toArray⟩ }
  let h' := setH h "runtime" fun hs =>
    { hs with module := { hs.module with globals := m.globals }, symbols := hs.symbols ++ tbl }
  if s'.embedsGlobals h' then fail "the bytes in the other section: accepted"

-- What `GlobalsRead` gives a reader of a word inside a global: with `embedsGlobals` the range of the
-- global lies inside the code, so the address `off + k` does not wrap modulo `2 ^ 256`, and the
-- window of the global's bytes at `(off + k) % 2 ^ 256`, which is where `evm_code_load` reads, is
-- the window at `off + k`.
example {hs : HSection} {code : ByteArray} {codeSize : Nat}
    (he : hs.embedsGlobals code codeSize = true) (hcode : code.size < 2 ^ 256)
    {g : HGlobal} (hg : g ∈ hs.module.globals) {off size : Nat}
    (hsym : hs.ctx.symbol g.name = some (off, size)) {k n : Nat} (hkn : k + n ≤ size) :
    ∃ bs, encodeGlobal hs.module.structs g.ty g.init = some bs ∧
      ∀ args : ByteArray, (code ++ args).readWithPadding ((off + k) % 2 ^ 256) n =
        bs.extract k (k + n) := by
  obtain ⟨hrange, bs, hbs, hread⟩ := globalsRead_window (HSection.globalsRead_of_embeds he) hg hsym hkn
  have hlt : off + k < 2 ^ 256 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  exact ⟨bs, hbs, hread⟩

-- `embedsGlobals` is part of `placeCheck`: with the fixture's records, a global that passes keeps
-- `placeCheck` true, and one whose data byte is flipped makes it false, though S14 of each section
-- and the spill links still accept (`embedsGlobals` is the one conjunct that fails).
#eval show IO Unit from do
  let (_, _, rr, ri) ← IO.ofExcept (slice1FixtureOf (← IO.FS.readFile fixture))
  let place : Sidecar → H.Object → Bool := fun s h => s.placeCheck h rr ri
  let rest : Sidecar → H.Object → Bool := fun s h =>
    placeSec s.asLowered h.runtime "runtime" rr && placeSec s.asLowered h.init "init" ri &&
      spillLinkSec s h.runtime "runtime" rr && spillLinkSec s h.init "init" ri
  let (s, h) ← load
  unless place s h do fail "the fixture's placeCheck"
  for sec in ["runtime", "init"] do
    expect s!"placeCheck with a global ({sec})" true (verdictWith place sec [g16] d16 [("$g", 0, 6)])
    expect s!"placeCheck, byte flipped ({sec})" false
      (verdictWith place sec [g16] (d16.set 0 (d16[0]! ^^^ 1)) [("$g", 0, 6)])
    expect s!"the rest of placeCheck, byte flipped ({sec})" true
      (verdictWith rest sec [g16] (d16.set 0 (d16[0]! ^^^ 1)) [("$g", 0, 6)])
    expect s!"placeCheck, offset moved ({sec})" false (verdictWith place sec [g16] d16 [("$g", 1, 6)])
    expect s!"placeCheck, undeclared symbol ({sec})" false
      (verdictWith place sec [g16] d16 [("$g", 0, 6), ("$h", 0, 6)])

end Fe.Sonatina.Stage3.Place.GlobalsTests
