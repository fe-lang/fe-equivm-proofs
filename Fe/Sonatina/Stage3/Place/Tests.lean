import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Place.Sidecar

/-!
# Tests of the S14 check

Real sections of corpus v18 (`-O0`, sidecar version 11), under the placement records the compiler
wrote into their sidecars, checked in the kernel, with mutants of the parsed records; `placeCheck`
of a real sidecar whose modules declare another fixed memory limit or none; the reader of the
record on small lowerings; and small hand-written sections, accepted, with a rejected mutant for each rule and
for each attack of design §5.5 that applies without free-pointer restores (attacks 10, 16–19,
21, 27 for S8, S5 and S1; 3, 8, 22 for S3; 7 and the call footprint for S7; 9 for S6), and
transient heap blocks (S10a: a block used after another allocation, a pointer stored, a block
passed to or live across a call to a function that allocates, a block live across a loop's back
edge that allocates; the real sections `FeCodeScalar`'s init, `NestedMsgReceiver`'s runtime and
`Caller`'s runtime accepted, `Store`'s runtime rejected by S3 in a callee), and spill reserves (S9) next to an exact
base, a fixed block and a terminal buffer.  The small ones run by `#guard`.
-/

namespace Fe.Sonatina.Stage3.Place.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

/-! ## Real sections -/

place_fixture feConstantRt "Fe/Sonatina/Stage3/Place/Tests/FeConstant.O0.sidecar.json" "runtime"
place_fixture feErc20Rt "Fe/Sonatina/Stage3/Place/Tests/FeERC20.O0.sidecar.json" "runtime"
place_fixture feErc20Init "Fe/Sonatina/Stage3/Place/Tests/FeERC20.O0.sidecar.json" "init"

example : check feConstantRt.src feConstantRt.low feConstantRt.efp feConstantRt.rec = true := by
  decide +kernel
example : check feErc20Rt.src feErc20Rt.low feErc20Rt.efp feErc20Rt.rec = true := by
  decide +kernel
example : check feErc20Init.src feErc20Init.low feErc20Init.efp feErc20Init.rec = true := by
  decide +kernel

-- Transient heap blocks (S10a), in real sections: `FeCodeScalar`'s init copies the runtime
-- code and a word into one (`evm_malloc`, `ptr_to_int`, `evm_code_copy`, `evm_mcopy`,
-- `evm_return`); `Caller`'s runtime (`msg_nested_array_arg`, `-O1`, the S13Tests fixture) passes two to
-- `decode_returndata`, which only loads.  `NestedMsgReceiver`'s runtime did so in corpus v21; the compiler of
-- corpus v22 puts that object on the stack, so its section is placed with no heap block.
place_fixture feCodeScalarInit "Fe/Sonatina/Stage3/Place/Tests/FeCodeScalar.O0.sidecar.json" "init"
place_fixture nestedRt "Fe/Sonatina/Stage3/Place/Tests/NestedMsgReceiver.O0.sidecar.json" "runtime"
place_fixture callerRt "Fe/Sonatina/Stage3/Steps/S13Tests/Caller.O1.sidecar.json" "runtime"
place_fixture storeRt "Fe/Sonatina/Stage3/Place/Tests/Store.O0.sidecar.json" "runtime"

example : check feCodeScalarInit.src feCodeScalarInit.low feCodeScalarInit.efp
    feCodeScalarInit.rec = true := by decide +kernel
example : check nestedRt.src nestedRt.low nestedRt.efp nestedRt.rec = true := by decide +kernel
example : check callerRt.src callerRt.low callerRt.efp callerRt.rec = true := by decide +kernel

#guard feCodeScalarInit.rec.funcs.any fun fr => fr.mallocs.any (·.2 matches .heap _ none false)
#guard callerRt.rec.funcs.any fun fr => fr.mallocs.any (·.2 matches .heap _ none false)
#guard storeRt.rec.funcs.any fun fr => fr.mallocs.any (·.2 matches .heap _ none false)

-- `Store`'s two transient blocks are passed to functions that store the pointer parameter into
-- their own `alloca`s: S3 rejects it there (the planner's analysis follows memory, the check's
-- does not).
#guard ((diagnose storeRt.src storeRt.low storeRt.efp storeRt.rec).getD "").startsWith "S3"

-- The record's heap floor is the entry free pointer.
#guard (diagnose feCodeScalarInit.src feCodeScalarInit.low feCodeScalarInit.efp
  { feCodeScalarInit.rec with heapLo := feCodeScalarInit.rec.heapLo + 32 }).isSome
#guard feCodeScalarInit.rec.heapLo == feCodeScalarInit.efp.getD 0 && feCodeScalarInit.efp.isSome

-- Each of the three sections ends its panics with `evm_revert_word`, so the checks above cover
-- its lowering.
#guard [feConstantRt.src, feErc20Rt.src, feErc20Init.src].all fun s =>
  s.module.funcs.any fun f => f.blocks.any (·.term matches .revertWord ..)

/-- A wrong word for one `alloca` of FeConstant's runtime is a rejection. -/
def feConstantBadWord : Record :=
  { feConstantRt.rec with funcs := feConstantRt.rec.funcs.map fun fr =>
      { fr with allocas := fr.allocas.map fun (x, l) => (x, .scratch (l.word + 1)) } }

#guard feConstantRt.rec.funcs.any (!·.allocas.isEmpty)
#guard (diagnose feConstantRt.src feConstantRt.low feConstantRt.efp feConstantBadWord).isSome

/-- The record's block map with two source blocks of a function swapped is a rejection. -/
def feErc20InitBadBlocks : Record :=
  { feErc20Init.rec with funcs := feErc20Init.rec.funcs.map fun fr =>
      { fr with blockMap := fr.blockMap.map fun bm => match bm with
        | (a, x) :: (b, y) :: rest => (a, y) :: (b, x) :: rest
        | l => l } }

#guard feErc20Init.rec.funcs.any fun fr => (fr.blockMap.getD []).length ≥ 2
#guard (diagnose feErc20Init.src feErc20Init.low feErc20Init.efp feErc20InitBadBlocks).isSome

/-- The heap mallocs of FeERC20's init made transient or exact-base: the machine statements are
    those of a bumping malloc, so the first is a translation rejection and the second a rejection
    of rule E (the base 0 is not the entry free pointer). -/
def feErc20InitHeap (g : Nat → Option Nat → Bool → Malloc) : Record :=
  { feErc20Init.rec with funcs := feErc20Init.rec.funcs.map fun fr =>
      { fr with mallocs := fr.mallocs.map fun (x, m) => match m with
        | .heap b e u => (x, g b e u)
        | m => (x, m) } }

#guard feErc20Init.rec.funcs.any fun fr => fr.mallocs.any (·.2 matches .heap ..)
#guard ((diagnose feErc20Init.src feErc20Init.low feErc20Init.efp
  (feErc20InitHeap fun b e _ => .heap b e false)).getD "").startsWith "translation"
#guard ((diagnose feErc20Init.src feErc20Init.low feErc20Init.efp
  (feErc20InitHeap fun b _ u => .heap b (some 0) u)).getD "").startsWith "E:"

/-! ## The word terminals (`-O1`) -/

-- `evm_return_word` and `evm_revert_bare_word` are expanded by machine lowering to `evm_mstore 0 w; evm_return 0 32` and
-- `evm_mstore 0 w; evm_revert 0 32`: the check accepts the runtime sections of `FeConstant` and `RevertingNft` at `-O1`, which have one each.
place_fixture feConstantO1Rt "Fe/Sonatina/Stage3/Steps/S13Tests/FeConstant.O1.sidecar.json" "runtime"
place_fixture revertingNftO1Rt "Fe/Sonatina/Stage3/Steps/S13Tests/RevertingNft.O1.sidecar.json" "runtime"

example : check feConstantO1Rt.src feConstantO1Rt.low feConstantO1Rt.efp feConstantO1Rt.rec = true := by
  decide +kernel
example : check revertingNftO1Rt.src revertingNftO1Rt.low revertingNftO1Rt.efp revertingNftO1Rt.rec = true := by
  decide +kernel

-- Exact bases (rule E), in real `-O1` sections: `FeCodeScalar`'s init has an exact transient block
-- of variable size and an exact bump of 32 bytes; `Identity`'s runtime an exact bump of variable
-- size; `Holder`'s runtime exact bumps of size 0 (a call's output buffer).
place_fixture feCodeScalarO1Init "Fe/Sonatina/Stage3/Place/Tests/FeCodeScalar.O1.sidecar.json" "init"
place_fixture identityO1Rt "Fe/Sonatina/Stage3/Place/Tests/Identity.O1.sidecar.json" "runtime"
place_fixture holderO1Rt "Fe/Sonatina/Stage3/Place/Tests/Holder.O1.sidecar.json" "runtime"

example : check feCodeScalarO1Init.src feCodeScalarO1Init.low feCodeScalarO1Init.efp
    feCodeScalarO1Init.rec = true := by decide +kernel
example : check identityO1Rt.src identityO1Rt.low identityO1Rt.efp identityO1Rt.rec = true := by
  decide +kernel
example : check holderO1Rt.src holderO1Rt.low holderO1Rt.efp holderO1Rt.rec = true := by
  decide +kernel

-- Fixed blocks (rule F), in real `-O1` sections: `PayableReturnBox`'s runtime has a `program` block
-- of 64 bytes at address 0 (address-0 mode); `Runner`'s a size-0 `exact_entry` block next to an
-- exact bump; `Texts`' `private_static` block of 128 bytes in its frame; `Factory`'s `program`
-- blocks of variable size (`evm_create2`'s init code).
place_fixture payableBoxO1Rt "Fe/Sonatina/Stage3/Place/Tests/PayableReturnBox.O1.sidecar.json" "runtime"
place_fixture runnerO1Rt "Fe/Sonatina/Stage3/Place/Tests/Runner.O1.sidecar.json" "runtime"
place_fixture textsO1Rt "Fe/Sonatina/Stage3/Place/Tests/Texts.O1.sidecar.json" "runtime"
place_fixture factoryO1Rt "Fe/Sonatina/Stage3/Place/Tests/Factory.O1.sidecar.json" "runtime"

example : check payableBoxO1Rt.src payableBoxO1Rt.low payableBoxO1Rt.efp payableBoxO1Rt.rec = true := by
  decide +kernel
example : check runnerO1Rt.src runnerO1Rt.low runnerO1Rt.efp runnerO1Rt.rec = true := by
  decide +kernel
example : check textsO1Rt.src textsO1Rt.low textsO1Rt.efp textsO1Rt.rec = true := by
  decide +kernel
example : check factoryO1Rt.src factoryO1Rt.low factoryO1Rt.efp factoryO1Rt.rec = true := by
  decide +kernel

-- Rule E with a call summary, in a real `-O1` section: `MerkleVerifier`'s runtime calls helper
-- functions before its exact-base block.
place_fixture merkleO1Rt "Fe/Sonatina/Stage3/Place/Tests/MerkleVerifier.O1.sidecar.json" "runtime"

example : check merkleO1Rt.src merkleO1Rt.low merkleO1Rt.efp merkleO1Rt.rec = true := by
  decide +kernel

/-- A section's non-terminal fixed blocks moved to base `b`. -/
def withFixedBase (r : Record) (b : Nat) : Record :=
  { r with funcs := r.funcs.map fun fr =>
      { fr with mallocs := fr.mallocs.map fun (x, m) => match m with
        | .fixed _ rule => if rule == .terminal then (x, m) else (x, .fixed b rule)
        | m => (x, m) } }

#guard payableBoxO1Rt.rec.funcs.any fun fr => fr.mallocs.any (·.2 matches .fixed _ .program)
#guard (diagnose payableBoxO1Rt.src payableBoxO1Rt.low payableBoxO1Rt.efp
  (withFixedBase payableBoxO1Rt.rec 64)).isSome
#guard (diagnose factoryO1Rt.src factoryO1Rt.low factoryO1Rt.efp
  (withFixedBase factoryO1Rt.rec 64)).isSome

-- Rule S4 in a real `-O1` section: `address_static_method/Relay`'s runtime has a `program` block of
-- variable size at 96, whose range `[96, 2^256)` meets the heap floor 160, next to two exact
-- transient blocks, and no malloc that bumps the free pointer.
place_fixture relayO1Rt "Fe/Sonatina/Stage3/Place/Tests/Relay.O1.sidecar.json" "runtime"

example : check relayO1Rt.src relayO1Rt.low relayO1Rt.efp relayO1Rt.rec = true := by
  decide +kernel

/-- A section's heap mallocs made bumping ones at no exact base. -/
def withBumps (r : Record) : Record :=
  { r with funcs := r.funcs.map fun fr =>
      { fr with mallocs := fr.mallocs.map fun (x, m) => match m with
        | .heap b _ _ => (x, .heap b none true)
        | m => (x, m) } }

#guard relayO1Rt.rec.funcs.any fun fr => fr.mallocs.any (·.2 matches .fixed _ .program)
#guard ((diagnose relayO1Rt.src relayO1Rt.low relayO1Rt.efp (withBumps relayO1Rt.rec)).getD "").startsWith
  "S4"

/-- A section's exact bases changed to `b`. -/
def withExactBase (r : Record) (b : Nat) : Record :=
  { r with funcs := r.funcs.map fun fr =>
      { fr with mallocs := fr.mallocs.map fun (x, m) => match m with
        | .heap mb (some _) u => (x, .heap mb (some b) u)
        | m => (x, m) } }

#guard feCodeScalarO1Init.rec.funcs.any fun fr => fr.mallocs.any (·.2 matches .heap _ (some _) _)
#guard ((diagnose feCodeScalarO1Init.src feCodeScalarO1Init.low feCodeScalarO1Init.efp
  (withExactBase feCodeScalarO1Init.rec 64)).getD "").startsWith "E:"
-- An exact malloc made a plain one: the machine does not read the free pointer.
#guard ((diagnose feCodeScalarO1Init.src feCodeScalarO1Init.low feCodeScalarO1Init.efp
  { feCodeScalarO1Init.rec with funcs := feCodeScalarO1Init.rec.funcs.map fun fr =>
    { fr with mallocs := fr.mallocs.map fun (x, m) => match m with
      | .heap mb (some _) u => (x, .heap mb none u)
      | m => (x, m) } }).getD "").startsWith "translation"

#guard feConstantO1Rt.src.module.funcs.any fun f => f.blocks.any (·.term matches .returnWord ..)
#guard revertingNftO1Rt.src.module.funcs.any fun f => f.blocks.any (·.term matches .revertBareWord ..)

/-- The section with each of its terminators `t` replaced by `g t`. -/
def mapTerms (s : HSection) (g : HTerm → HTerm) : HSection :=
  { s with module := { s.module with funcs := s.module.funcs.map fun f =>
      { f with blocks := f.blocks.map fun b => { b with term := g b.term } } } }

/-- A word return made a revert, and conversely: the machine terminator is the other one. -/
def swapWordTerms : HTerm → HTerm
  | .returnWord w => .revertBareWord w
  | .revertBareWord w => .returnWord w
  | t => t

/-- A word terminal that returns another word: the machine stores the first. -/
def otherWord : HTerm → HTerm
  | .returnWord _ => .returnWord (.imm 256 7)
  | .revertBareWord _ => .revertBareWord (.imm 256 7)
  | t => t

#guard (diagnose (mapTerms feConstantO1Rt.src swapWordTerms) feConstantO1Rt.low feConstantO1Rt.efp feConstantO1Rt.rec).isSome
#guard (diagnose (mapTerms revertingNftO1Rt.src swapWordTerms) revertingNftO1Rt.low revertingNftO1Rt.efp revertingNftO1Rt.rec).isSome
#guard (diagnose (mapTerms feConstantO1Rt.src otherWord) feConstantO1Rt.low feConstantO1Rt.efp feConstantO1Rt.rec).isSome
#guard (diagnose (mapTerms revertingNftO1Rt.src otherWord) revertingNftO1Rt.low revertingNftO1Rt.efp revertingNftO1Rt.rec).isSome

/-! ## The fixed memory limit (`placeSec`) -/

/-- `placeCheck` of a sidecar's text, read as `slice1_fixture` reads it. -/
def placeCheckOf (text : String) : Except String Bool := do
  let (s, h, rr, ri) ← slice1FixtureOf text
  return s.placeCheck h rr ri

-- FeConstant's sidecar declares the limit 0 in each of its five module texts (`ir`, and each
-- section's `source_ir` and `machine_ir`), and in the declarations of the early record (version 11:
-- `start_decls` and the `decls` of the passes that changed them), which `placeCheck` does not read.
-- `placeCheck` accepts it, also with the limit written
-- in decimal, and rejects it with the limit `0x20` or with no declaration (the line removed).
#eval show IO Unit from do
  let text ← IO.FS.readFile "Fe/Sonatina/Stage3/Place/Tests/FeConstant.O0.sidecar.json"
  let decl := "evm_fixed_memory_limit = 0x0\\n"
  unless (text.splitOn decl).length ≥ 6 do throw (IO.userError "expected five declarations at least")
  for (what, t, want) in [("0x0", text, true),
      ("0", text.replace decl "evm_fixed_memory_limit = 0\\n", true),
      ("0x20", text.replace decl "evm_fixed_memory_limit = 0x20\\n", false),
      ("none", text.replace decl "", false)] do
    match placeCheckOf t with
    | .ok b => unless b == want do throw (IO.userError s!"limit {what}: placeCheck gives {b}")
    | .error e => throw (IO.userError s!"limit {what}: {e}")

/-! ## The reader (`Read.lean`) -/

/-- JSON written with `'` for `"`. -/
def q (s : String) : String := s.replace "'" "\""

/-- A section lowering with one function `f`, as version 11 writes it, with the given `allocas`,
    `mallocs`, `frame.stable` and `spills`. -/
def lowering (allocas mallocs stable : String) (spills : String := "") : String := q s!"
\{'arena_base': 160, 'fixed_slot_spills': true, 'funcs': [\{'name': 'f',
  'allocas': [{allocas}], 'mallocs': [{mallocs}], 'restores_free_ptr': false,
  'spills': [{spills}],
  'lowered_blocks': [[0, 0], [2, 1]],
  'spill_reserve': \{'scratch': \{'start': 0, 'words': 0}, 'stable': \{'start': 8, 'words': 2}},
  'frame': \{'stable': {stable}, 'lazy_frame': false, 'call_preserves': []}}]}"

def readL (allocas mallocs : String) (stable : String := "'none'") (spills : String := "") :
    Except String Record :=
  (Lean.Json.parse (lowering allocas mallocs stable spills) >>= readPlacement).map (·.record)

def okL (allocas mallocs : String) (stable : String := "'none'") (spills : String := "") :
    Option FuncRec :=
  match readL allocas mallocs stable spills with
  | .ok r => r.funcs.head?
  | .error _ => none

def errL (allocas mallocs : String) (stable : String := "'none'") : Bool :=
  (readL allocas mallocs stable) matches .error _

def heapJ (clamp : Bool) : String :=
  s!"\{'value': 3, 'placement': \{'heap': \{'min_base': 1152, 'exact_base': null,
    'update_free_ptr': true, 'needs_dyn_sp_clamp': {clamp}, 'free_ptr_floor': 1152}}}"

def fixedJ (rule : String) : String :=
  s!"\{'value': 5, 'placement': \{'fixed': \{'base': 3104, 'rule': '{rule}'}}}"

def readFR : FuncRec :=
  { name := "f", allocas := [(0, .stable 4), (1, .scratch 0)]
    mallocs := [(3, .heap 1152 none true), (5, .fixed 3104 .terminal)]
    reserves := [(8, 10)], blockMap := some [(0, 0), (2, 1)] }

-- Every field, read.
#guard (readL "{'value': 0, 'loc': {'stable_abs': 4}, 'words': 2},
    {'value': 1, 'loc': {'scratch_abs': 0}, 'words': 1}" (heapJ false ++ ", " ++ fixedJ "terminal")).toOption ==
  some { arenaBase := 160, fixedSlots := true, funcs := [readFR] }
-- The derived fields: the clamp from a heap malloc, the dynamic frame from `frame.stable`.
#guard (okL "" (heapJ true)).map (·.dynSpClamp) == some true
#guard (okL "" "" "'dynamic_frame'").map (·.dynFrame) == some true
#guard (okL "" "" "{'abs': {'base_word': 3}}").map (·.dynFrame) == some false
-- The fixed slots: the memory words below 64 of the spills, each once; a word at 64, a frame
-- slot and a rematerialized value are none.
def spillJ (loc : String) : String := s!"\{'value': 7, 'location': {loc}, 'stores': [], 'reloads': []}"
#guard (okL "" "" (spills := ", ".intercalate (["{'memory': 0}", "{'memory': 32}", "{'memory': 0}",
    "{'memory': 64}", "{'frame': 3}", "'rematerialized'"].map spillJ))).map (·.slots) == some [0, 32]
#guard (okL "" "" (spills := spillJ "{'memory': 8}")).map (·.slots) == some [8]
-- The fixed rules.
#guard (okL "" (fixedJ "exact_entry")).map (·.mallocs) == some [(5, .fixed 3104 .exactEntry)]
#guard (okL "" (fixedJ "private_static")).map (·.mallocs) == some [(5, .fixed 3104 .privateStatic)]
#guard errL "" (fixedJ "other")
-- An `alloca` in a dynamic frame has no location: the record is not read.
#guard errL "{'value': 0, 'loc': {'stable_frame': 2}, 'words': 1}" "" "'dynamic_frame'"
-- Unknown or missing keys, and a location with two keys.
#guard errL "{'value': 0, 'loc': {'stack': 2}, 'words': 1}" ""
#guard errL "{'value': 0, 'loc': {'scratch_abs': 2}}" ""
#guard errL "{'value': 0, 'loc': {'scratch_abs': 2, 'stable_abs': 2}, 'words': 1}" ""
#guard errL "" ((heapJ false).replace "free_ptr_floor" "floor")

/-! ## Small sections -/

/-- The first rule `diagnose` names for the section `src` (entry `%main`) lowered to `mach`. -/
def run (src mach : String) (r : Record) (efp : Option Nat := none) : Option String :=
  match H.Parse.parseModule src, Fe.Sonatina.Parse.parseModule mach with
  | .ok hm, .ok mm =>
    let s : HSection := ⟨hm, "main", [(".", 0, 0)]⟩
    diagnose s mm efp ({ r with heapLo := efp.getD 0 }.withHints s mm)
  | .error e, _ => some s!"source: {e}"
  | _, .error e => some s!"machine: {e}"

/-- `run` with the section's symbols. -/
def runSyms (syms : List (String × Nat × Nat)) (src mach : String) (r : Record)
    (efp : Option Nat := none) : Option String :=
  match H.Parse.parseModule src, Fe.Sonatina.Parse.parseModule mach with
  | .ok hm, .ok mm =>
    let s : HSection := ⟨hm, "main", syms⟩
    diagnose s mm efp ({ r with heapLo := efp.getD 0 }.withHints s mm)
  | .error e, _ => some s!"source: {e}"
  | _, .error e => some s!"machine: {e}"

/-- The rule a rejection names: the part of its reason before the colon. -/
def rule (d : Option String) : String :=
  match d with
  | some s => (s.splitOn ":").headD s
  | none => "accepted"

def fr (name : String) (allocas : List (Nat × Loc) := []) (mallocs : List (Nat × Malloc) := [])
    : FuncRec := { name, allocas, mallocs }

def rec1 (arena : Nat) (fs : List FuncRec) : Record := { arenaBase := arena, funcs := fs }

/-- An `alloca`, a store, a load, and a return of the cell. -/
def s1 : String := "
func private %main() {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 7.i256 i256;
        v2.i256 = mload v1 i256;
        evm_return v1 32.i256;
}
"
def m1 : String := "
func private %main() {
    block0:
        evm_mstore 160.i256 7.i256;
        v0.i256 = evm_mload 160.i256;
        evm_return 160.i256 32.i256;
}
"
def r1 : Record := rec1 160 [fr "main" [(1, .scratch 0)]]

#guard rule (run s1 m1 r1) == "accepted"
-- The machine stores at another word than the record's.
#guard rule (run s1 (m1.replace "evm_mstore 160" "evm_mstore 192") r1) == "translation"
-- No location for the `alloca`.
#guard rule (run s1 m1 (rec1 160 [fr "main"])) == "S2"
-- The machine loads from another address.
#guard rule (run s1 (m1.replace "evm_mload 160" "evm_mload 192") r1) == "translation"
-- The machine returns a different length.
#guard rule (run s1 (m1.replace "evm_return 160.i256 32" "evm_return 160.i256 64") r1) == "translation"

/-! ### S1, S2, S4, S5 -/

/-- A heap malloc of 64 bytes, a store into it, and a return of it. -/
def s2 : String := "
func private %main() {
    block0:
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        evm_return v1 32.i256;
}
"
def m2 : String := "
func private %main() {
    block0:
        v0.i256 = evm_mload 64.i256;
        v1.i256 = add v0 64.i256;
        evm_mstore 64.i256 v1;
        evm_mstore v0 7.i256;
        evm_return v0 32.i256;
}
"
def r2 : Record := rec1 160 [fr "main" [] [(1, .heap 128 none true)]]

#guard rule (run s2 m2 r2 (some 128)) == "accepted"
-- Attack 27: a heap site without an entry free pointer (its block would be at 0, under the
-- free-pointer slot).
#guard rule (run s2 m2 (rec1 160 [fr "main" [] [(1, .heap 0 none true)]])) == "S1"
#guard rule (run s2 m2 r2 (some 0x40)) == "S1"
-- Attack 21: an entry free pointer of 2^40.
#guard rule (run s2 m2 r2 (some (2 ^ 40))) == "S5"
-- A free-pointer restore.  A transient record with the machine statements of a bumping malloc is
-- a translation rejection, and so is an exact-base one, and a fixed one.
#guard rule (run s2 m2 { r2 with funcs := [{ fr "main" [] [(1, .heap 128 none true)] with restoresFp := true }] } (some 128)) == "S2"
#guard rule (run s2 m2 (rec1 160 [fr "main" [] [(1, .heap 128 none false)]]) (some 128)) == "translation"
#guard rule (run s2 m2 (rec1 160 [fr "main" [] [(1, .heap 128 (some 128) true)]]) (some 128)) == "translation"
#guard rule (run s2 m2 (rec1 160 [fr "main" [] [(1, .fixed 128 .program)]]) (some 128)) == "translation"
-- The machine does not bump the free pointer.
#guard rule (run s2 (m2.replace "evm_mstore 64.i256 v1;" "") r2 (some 128)) == "translation"
-- The bump is by the wrong size.
#guard rule (run s2 (m2.replace "add v0 64" "add v0 32") r2 (some 128)) == "translation"
-- Rule E, an exact base: the machine stores the entry free pointer plus the size, with no read.
def m2x : String := "
func private %main() {
    block0:
        v1.i256 = add 128.i256 64.i256;
        evm_mstore 64.i256 v1;
        evm_mstore 128.i256 7.i256;
        evm_return 128.i256 32.i256;
}
"
def rx : Record := rec1 160 [fr "main" [] [(1, .heap 128 (some 128) true)]]
#guard rule (run s2 m2x rx (some 128)) == "accepted"
-- The record's base is not the entry free pointer.
#guard rule (run s2 m2x (rec1 160 [fr "main" [] [(1, .heap 128 (some 192) true)]]) (some 128)) == "E"
-- The machine reads the free pointer, which an exact base does not.
#guard rule (run s2 m2 rx (some 128)) == "translation"
-- The machine stores another size.
#guard rule (run s2 (m2x.replace "add 128.i256 64" "add 128.i256 32") rx (some 128)) == "translation"
-- With a spill reserve (rule S9): the exact block at the heap floor 128, the reserve the frame words
-- `res` from 96.
def rxs (b : Nat) (res : List (Nat × Nat)) : Record :=
  { arenaBase := 96, funcs := [{ fr "main" [] [(1, .heap 128 (some b) true)] with reserves := res }] }
#guard rule (run s2 m2x (rxs 128 [(0, 1)]) (some 128)) == "accepted"
-- The record's base is not the entry free pointer: rule E, before S9.
#guard rule (run s2 m2x (rxs 192 [(0, 1)]) (some 128)) == "E"
-- The reserve `[96, 160)` reaches into the exact block.
#guard rule (run s2 m2x (rxs 128 [(0, 2)]) (some 128)) == "S9"
-- An exact-base transient block has no machine statement.
def s2t : String := "
func private %main() {
    block0:
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        evm_return v1 32.i256;
}
"
def m2t : String := "
func private %main() {
    block0:
        evm_mstore 128.i256 7.i256;
        evm_return 128.i256 32.i256;
}
"
#guard rule (run s2t m2t (rec1 160 [fr "main" [] [(1, .heap 128 (some 128) false)]]) (some 128)) == "accepted"
-- The record says bump while the machine leaves the free pointer, and conversely.
#guard rule (run s2t m2t (rec1 160 [fr "main" [] [(1, .heap 128 (some 128) true)]]) (some 128)) == "translation"
#guard rule (run s2 m2x (rec1 160 [fr "main" [] [(1, .heap 128 (some 128) false)]]) (some 128)) == "translation"
-- A second exact site after a bump: the free pointer has moved.
def s2b : String := "
func private %main() {
    block0:
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        v2.*i256 = evm_malloc 32.i256;
        mstore v2 8.i256 i256;
        evm_return v1 32.i256;
}
"
#guard rule (run s2b m2 (rec1 160 [fr "main" [] [(1, .heap 128 none true), (2, .heap 128 (some 128) true)]])
  (some 128)) == "E"
-- The machine module of the two-function sections, which the rule fails before it reads.
def mcf : String := "
func private %f() {
    block0:
        evm_stop;
}

func private %main() {
    block0:
        evm_stop;
}
"
-- An exact site after a call to a function that leaves the free pointer where it found it: the
-- function does not bump, or bumps nothing it did not itself keep.
def s2c : String := "
func private %f() {
    block0:
        evm_stop;
}

func private %main() {
    block0:
        call %f;
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        evm_return v1 32.i256;
}
"
def mck : String := "
func private %f() {
    block0:
        evm_stop;
}

func private %main() {
    block0:
        call %f;
        v1.i256 = add 128.i256 64.i256;
        evm_mstore 64.i256 v1;
        evm_mstore 128.i256 7.i256;
        evm_return 128.i256 32.i256;
}
"
#guard rule (run s2c mck (rec1 160 [fr "f", fr "main" [] [(1, .heap 128 (some 128) true)]]) (some 128)) == "accepted"
-- The machine does not call it.
#guard rule (run s2c (mck.replace "call %f;" "") (rec1 160 [fr "f", fr "main" [] [(1, .heap 128 (some 128) true)]]) (some 128)) == "translation"
-- The callee bumps the free pointer and returns, or calls a function that does.  (One that halts
-- after the bump never returns, and keeps it vacuously.)
def s2kb : String := "
func private %f() {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        mstore v1 8.i256 i256;
        return;
}

func private %main() {
    block0:
        call %f;
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        evm_return v1 32.i256;
}
"
#guard rule (run s2kb mcf (rec1 160 [fr "f" [] [(1, .heap 128 none true)], fr "main" [] [(1, .heap 128 (some 128) true)]]) (some 128)) == "E"
def s2kc : String := "
func private %g() {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        mstore v1 8.i256 i256;
        return;
}

func private %f() {
    block0:
        call %g;
        return;
}

func private %main() {
    block0:
        call %f;
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        evm_return v1 32.i256;
}
"
def mck3 : String := "
func private %g() {
    block0:
        evm_stop;
}

func private %f() {
    block0:
        evm_stop;
}

func private %main() {
    block0:
        evm_stop;
}
"
#guard rule (run s2kc mck3 (rec1 160 [fr "g" [] [(1, .heap 128 none true)], fr "f", fr "main" [] [(1, .heap 128 (some 128) true)]]) (some 128)) == "E"
-- A callee that bumps and then halts never returns: it keeps the free pointer vacuously.
def s2kh : String := "
func private %f() {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        mstore v1 8.i256 i256;
        evm_stop;
}

func private %main() {
    block0:
        call %f;
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        evm_return v1 32.i256;
}
"
def mkh : String := "
func private %f() {
    block0:
        v0.i256 = evm_mload 64.i256;
        v1.i256 = add v0 32.i256;
        evm_mstore 64.i256 v1;
        evm_mstore v0 8.i256;
        evm_stop;
}

func private %main() {
    block0:
        call %f;
        v1.i256 = add 128.i256 64.i256;
        evm_mstore 64.i256 v1;
        evm_mstore 128.i256 7.i256;
        evm_return 128.i256 32.i256;
}
"
#guard rule (run s2kh mkh (rec1 160 [fr "f" [] [(1, .heap 128 none true)], fr "main" [] [(1, .heap 128 (some 128) true)]]) (some 128)) == "accepted"
-- A callee that returns after a bump on one path only.
def s2kd : String := "
func private %f(v0.i256) {
    block0:
        br v0 block1 block2;
    block1:
        v1.*i256 = evm_malloc 32.i256;
        mstore v1 8.i256 i256;
        return;
    block2:
        return;
}

func private %main() {
    block0:
        call %f 1.i256;
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        evm_return v1 32.i256;
}
"
#guard rule (run s2kd mcf (rec1 160 [fr "f" [] [(1, .heap 128 none true)], fr "main" [] [(1, .heap 128 (some 128) true)]]) (some 128)) == "E"
-- An exact site outside the section entry.
def s2f : String := "
func private %f() {
    block0:
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        evm_stop;
}

func private %main() {
    block0:
        call %f;
        evm_stop;
}
"
#guard rule (run s2f mcf (rec1 160 [fr "f" [] [(1, .heap 128 (some 128) true)], fr "main"]) (some 128)) == "E"
-- An exact bump in a loop: the back edge comes from a block that has bumped.
def s2l : String := "
func private %main() {
    block0:
        jump block1;

    block1:
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        v3.i256 = evm_calldata_size;
        br v3 block1 block2;

    block2:
        evm_stop;
}
"
#guard rule (run s2l m2 (rec1 160 [fr "main" [] [(1, .heap 128 (some 128) true)]]) (some 128)) == "E"
-- No entry free pointer, or the entry is called.
#guard rule (run s2 m2x rx) == "S1"
-- Rule F, a fixed block that is not a terminal buffer (`program`, `private_static`, `exact_entry`):
-- the machine has no statement for it, and its range is the record's base and the size.
#guard rule (run s2t m2t (rec1 160 [fr "main" [] [(1, .fixed 128 .program)]])) == "accepted"
#guard rule (run s2t m2t (rec1 160 [fr "main" [] [(1, .fixed 128 .privateStatic)]])) == "accepted"
-- The machine puts it elsewhere.
#guard rule (run s2t m2t (rec1 160 [fr "main" [] [(1, .fixed 160 .program)]])) == "translation"
-- At address 0, in address-0 mode.
def m2z : String := "
func private %main() {
    block0:
        evm_mstore 0.i256 7.i256;
        evm_return 0.i256 32.i256;
}
"
#guard rule (run s2t m2z (rec1 160 [fr "main" [] [(1, .fixed 0 .program)]])) == "accepted"
-- Two blocks live together at one base.
def s2d : String := "
func private %main() {
    block0:
        v1.*i256 = evm_malloc 64.i256;
        v2.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        mstore v2 8.i256 i256;
        evm_return v1 32.i256;
}
"
def m2d : String := "
func private %main() {
    block0:
        evm_mstore 128.i256 7.i256;
        evm_mstore 128.i256 8.i256;
        evm_return 128.i256 32.i256;
}
"
#guard rule (run s2d m2d (rec1 160 [fr "main" [] [(1, .fixed 128 .program), (2, .fixed 128 .program)]])) == "S7"
#guard rule (run s2d m2d (rec1 160 [fr "main" [] [(1, .fixed 128 .program), (2, .fixed 192 .program)]])) == "translation"
-- With a heap: the block may end above the heap floor only where no malloc bumps the free pointer
-- (rule S4: then there is no heap block for it to meet), and it may not be live across a heap
-- allocation (A1, rule S7).
def s2h : String := "
func private %main() {
    block0:
        v1.*i256 = evm_malloc 64.i256;
        v2.*i256 = evm_malloc 32.i256;
        mstore v1 7.i256 i256;
        mstore v2 8.i256 i256;
        evm_return v1 32.i256;
}
"
def m2h : String := "
func private %main() {
    block0:
        v0.i256 = evm_mload 64.i256;
        evm_mstore 160.i256 7.i256;
        evm_mstore v0 8.i256;
        evm_return 160.i256 32.i256;
}
"
#guard rule (run s2h m2h (rec1 160 [fr "main" [] [(1, .fixed 160 .program), (2, .heap 128 none false)]])
  (some 128)) == "S7"
#guard rule (run s2h m2h (rec1 160 [fr "main" [] [(1, .fixed 160 .program), (2, .heap 128 none true)]])
  (some 128)) == "S4"
-- A block that meets the heap floor (`[96, 160)` against 128) in a section that never bumps: S4 lets
-- it through, A1 refuses it, since it is live across the transient allocation at the floor.
def m4h : String := "
func private %main() {
    block0:
        v0.i256 = evm_mload 64.i256;
        evm_mstore 96.i256 7.i256;
        evm_mstore v0 8.i256;
        evm_return 96.i256 32.i256;
}
"
#guard rule (run s2h m4h (rec1 160 [fr "main" [] [(1, .fixed 96 .program), (2, .heap 128 none false)]])
  (some 128)) == "S7"
-- The same block where a malloc bumps: S4.
#guard rule (run s2h m4h (rec1 160 [fr "main" [] [(1, .fixed 96 .program), (2, .heap 128 none true)]])
  (some 128)) == "S4"
-- Next to an exact transient block at the floor (rule E), live at the same time: A1 at the exact site.
def m4e : String := "
func private %main() {
    block0:
        evm_mstore 96.i256 7.i256;
        evm_mstore 128.i256 8.i256;
        evm_return 96.i256 32.i256;
}
"
#guard rule (run s2h m4e (rec1 160 [fr "main" [] [(1, .fixed 96 .program), (2, .heap 128 (some 128) false)]])
  (some 128)) == "S7"
-- Live apart (the shape of `address_static_method/Relay` and `ownable/NonOwnerCaller`): accepted.
def s4s : String := "
func private %main() {
    block0:
        v3.i256 = evm_calldata_size;
        br v3 block1 block2;

    block1:
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        evm_return v1 32.i256;

    block2:
        v2.*i256 = evm_malloc 32.i256;
        mstore v2 8.i256 i256;
        evm_return v2 32.i256;
}
"
def m4s : String := "
func private %main() {
    block0:
        v0.i256 = evm_calldata_size;
        br v0 block1 block2;

    block1:
        evm_mstore 96.i256 7.i256;
        evm_return 96.i256 32.i256;

    block2:
        evm_mstore 128.i256 8.i256;
        evm_return 128.i256 32.i256;
}
"
#guard rule (run s4s m4s (rec1 160 [fr "main" [] [(1, .fixed 96 .program), (2, .heap 128 (some 128) false)]])
  (some 128)) == "accepted"
-- The same where a malloc bumps (the second one a bumping heap malloc): S4.
#guard rule (run s4s m4s (rec1 160 [fr "main" [] [(1, .fixed 96 .program), (2, .heap 128 none true)]])
  (some 128)) == "S4"
-- A dynamic frame.
#guard rule (run s1 m1 { r1 with funcs := [{ fr "main" [(1, .scratch 0)] with dynFrame := true }] }) == "S1"

/-- S1 and S4 with an `alloca` and a heap site: the `alloca` meets the free-pointer slot, or
    lies above the heap floor. -/
def s3 : String := "
func private %main() {
    block0:
        v1.*i256 = alloca i256;
        v2.*i256 = evm_malloc 32.i256;
        mstore v1 7.i256 i256;
        evm_return v2 32.i256;
}
"
def m3 (a : Nat) : String := s!"
func private %main() \{
    block0:
        v0.i256 = evm_mload 64.i256;
        v1.i256 = add v0 32.i256;
        evm_mstore 64.i256 v1;
        evm_mstore {a}.i256 7.i256;
        evm_return v0 32.i256;
}
"
#guard rule (run s3 (m3 160) (rec1 160 [fr "main" [(1, .scratch 0)] [(2, .heap 256 none true)]]) (some 256)) == "accepted"
#guard rule (run s3 (m3 64) (rec1 64 [fr "main" [(1, .scratch 0)] [(2, .heap 256 none true)]]) (some 256)) == "S1"
#guard rule (run s3 (m3 512) (rec1 160 [fr "main" [(1, .scratch 11)] [(2, .heap 256 none true)]]) (some 256)) == "S4"

/-! ### S3 -/

-- Attacks 3 and 22: an `alloca`'s address stored as data.
def s4 : String := "
func private %main() {
    block0:
        v1.*i256 = alloca i256;
        v2.i256 = ptr_to_int v1 i256;
        mstore v1 v2 i256;
        evm_return v1 32.i256;
}
"
def m4 : String := "
func private %main() {
    block0:
        evm_mstore 160.i256 160.i256;
        evm_return 160.i256 32.i256;
}
"
#guard rule (run s4 m4 r1) == "S3"

-- Attack 8: an `alloca`'s address returned (through a parameter that carries it).
def s5 : String := "
func private %f(v0.*i256) -> *i256 {
    block0:
        return v0;
}

func private %main() {
    block0:
        v1.*i256 = alloca i256;
        v2.*i256 = call %f v1;
        v3.i256 = mload v2 i256;
        evm_return v1 32.i256;
}
"
def m5 : String := "
func private %f(v0.i256) -> i256 {
    block0:
        return v0;
}

func private %main() {
    block0:
        v0.i256 = call %f 160.i256;
        v1.i256 = evm_mload v0;
        evm_return 160.i256 32.i256;
}
"
#guard rule (run s5 m5 (rec1 160 [fr "f", fr "main" [(1, .scratch 0)]])) == "S3"

/-! ### S7 -/

-- Attack 7: a loop's phi keeps the previous iteration's `alloca` while it runs again.
def s6 : String := "
func private %main() {
    block0:
        v9.*i256 = alloca i256;
        jump block1;

    block1:
        v1.*i256 = phi (v9 block0) (v2 block1);
        v2.*i256 = alloca i256;
        mstore v2 1.i256 i256;
        mstore v1 2.i256 i256;
        v3.i256 = evm_calldata_size;
        br v3 block1 block2;

    block2:
        evm_stop;
}
"
def m6 : String := "
func private %main() {
    block0:
        jump block1;

    block1:
        v0.i256 = phi (192.i256 block0) (160.i256 block1);
        evm_mstore 160.i256 1.i256;
        evm_mstore v0 2.i256;
        v1.i256 = evm_calldata_size;
        br v1 block1 block2;

    block2:
        evm_stop;
}
"
#guard rule (run s6 m6 (rec1 160 [fr "main" [(9, .scratch 1), (2, .scratch 0)]])) == "S7"

-- An `alloca` live across a call whose callee's frame is at the same word.
def s7 : String := "
func private %f() {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 5.i256 i256;
        return;
}

func private %main() {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 7.i256 i256;
        call %f;
        evm_return v1 32.i256;
}
"
def m7 (a : Nat) : String := s!"
func private %f() \{
    block0:
        evm_mstore 160.i256 5.i256;
        return;
}

func private %main() \{
    block0:
        evm_mstore {a}.i256 7.i256;
        call %f;
        evm_return {a}.i256 32.i256;
}
"
#guard rule (run s7 (m7 160) (rec1 160 [fr "f" [(1, .scratch 0)], fr "main" [(1, .scratch 0)]])) == "S7"
#guard rule (run s7 (m7 192) (rec1 160 [fr "f" [(1, .scratch 0)], fr "main" [(1, .stable 1)]])) == "accepted"

/-! ### S6 -/

-- Attack 9: a terminal buffer's suffix reads memory.
def s8 (extra : String) : String := s!"
func private %main() \{
    block0:
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
{extra}        evm_revert v1 32.i256;
}
"
def m8 (extra : String) : String := s!"
func private %main() \{
    block0:
        evm_mstore 512.i256 7.i256;
{extra}        evm_revert 512.i256 32.i256;
}
"
def r8 : Record := rec1 160 [fr "main" [] [(1, .fixed 512 .terminal)]]
#guard rule (run (s8 "") (m8 "") r8) == "accepted"
#guard rule (run (s8 "        v2.i256 = mload v1 i256;\n") (m8 "        v0.i256 = evm_mload 512.i256;\n") r8) == "S6"
#guard rule (run (s8 "        v2.i256 = evm_calldata_size;\n        evm_sstore 0.i256 v2;\n")
  (m8 "        v0.i256 = evm_calldata_size;\n        evm_sstore 0.i256 v0;\n") r8) == "S6"

/-! ### S9: fixed blocks and terminal buffers next to a spill reserve -/

/-- `r` with the spill reserve `res` (frame words) on `main`. -/
def withRes (r : Record) (res : List (Nat × Nat)) : Record :=
  { r with funcs := r.funcs.map fun fr => if fr.name == "main" then { fr with reserves := res } else fr }

/-- `diagnose` of a small section under `r`, its hints and certificates filled in, then changed by
    `g`. -/
def runWith (src mach : String) (r : Record) (g : Record → Record) : Option String :=
  match H.Parse.parseModule src, Fe.Sonatina.Parse.parseModule mach with
  | .ok hm, .ok mm =>
    let s : HSection := ⟨hm, "main", [(".", 0, 0)]⟩
    diagnose s mm none (g (r.withHints s mm))
  | .error e, _ => some s!"source: {e}"
  | _, .error e => some s!"machine: {e}"

/-- The footprint certificate with the range `x` left out. -/
def dropFp (x : Range) (r : Record) : Record :=
  { r with fpCert := r.fpCert.map (·.map fun (k, rs) => (k, rs.filter (· != x))) }

-- A fixed block `[128, 192)` (rule F): a reserve `[224, 256)` misses it, `[160, 192)` meets it.
#guard rule (run s2t m2t (withRes (rec1 160 [fr "main" [] [(1, .fixed 128 .program)]]) [(2, 3)])) ==
  "accepted"
#guard rule (run s2t m2t (withRes (rec1 160 [fr "main" [] [(1, .fixed 128 .program)]]) [(0, 1)])) ==
  "S9"
-- A terminal buffer `[512, 576)` (rule S6): a reserve `[160, 192)` misses it, `[512, 544)` meets it.
#guard rule (run (s8 "") (m8 "") (withRes r8 [(0, 1)])) == "accepted"
#guard rule (run (s8 "") (m8 "") (withRes r8 [(11, 12)])) == "S9"
-- The terminal buffer's range left out of the footprint, which the words the callers protect miss.
#guard rule (runWith (s8 "") (m8 "") (withRes r8 [(0, 1)]) id) == "accepted"
#guard rule (runWith (s8 "") (m8 "") (withRes r8 [(0, 1)]) (dropFp (512, 576))) == "S7"

/-! ### S10a, transient heap blocks -/

-- A transient block: the machine reads the free pointer and does not t_bump it.
def t_s12 : String := "
func private %main() {
    block0:
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        evm_return v1 32.i256;
}
"
def t_m12 : String := "
func private %main() {
    block0:
        v0.i256 = evm_mload 64.i256;
        evm_mstore v0 7.i256;
        evm_return v0 32.i256;
}
"
def t_r12 : Record := rec1 160 [fr "main" [] [(1, .heap 128 none false)]]
#guard rule (run t_s12 t_m12 t_r12 (some 128)) == "accepted"
-- The machine bumps the free pointer, or computes the size, or reads another slot.
#guard rule (run t_s12 m2 t_r12 (some 128)) == "translation"
#guard rule (run t_s12 (t_m12.replace "evm_mload 64" "evm_mload 96") t_r12 (some 128)) == "translation"
-- The same statements with a bumping record.
#guard rule (run t_s12 t_m12 (rec1 160 [fr "main" [] [(1, .heap 128 none true)]]) (some 128)) == "translation"
-- No entry free pointer, or one below the free-pointer slot's end: S1 as for a bumping malloc.
#guard rule (run t_s12 t_m12 t_r12) == "S1"
#guard rule (run t_s12 t_m12 t_r12 (some 0x40)) == "S1"

-- A block used after another allocation: the later one makes the earlier unusable (A1).
def t_s13 (order : Bool) : String :=
  "\nfunc private %main() {\n    block0:\n" ++
  (if order then "        v1.*i256 = evm_malloc 32.i256;\n        v2.*i256 = evm_malloc 32.i256;\n"
   else "        v2.*i256 = evm_malloc 32.i256;\n        v1.*i256 = evm_malloc 32.i256;\n") ++
  "        mstore v1 7.i256 i256;\n        evm_return v1 32.i256;\n}\n"
def t_bump (a b : Nat) : String :=
  s!"        v{a}.i256 = evm_mload 64.i256;\n        v{b}.i256 = add v{a} 32.i256;\n        evm_mstore 64.i256 v{b};\n"
def t_m13 (order : Bool) : String :=
  "\nfunc private %main() {\n    block0:\n" ++
  (if order then "        v0.i256 = evm_mload 64.i256;\n" ++ t_bump 1 2
   else t_bump 0 1 ++ "        v2.i256 = evm_mload 64.i256;\n") ++
  s!"        evm_mstore {if order then "v0" else "v2"} 7.i256;\n" ++
  s!"        evm_return {if order then "v0" else "v2"} 32.i256;\n}\n"
-- v1 transient, then v2 bumping while v1 is live: S7.  v2 bumping, then v1 transient: accepted.
#guard rule (run (t_s13 true) (t_m13 true) (rec1 160 [fr "main" [] [(1, .heap 128 none false), (2, .heap 128 none true)]]) (some 128)) == "S7"
#guard rule (run (t_s13 false) (t_m13 false) (rec1 160 [fr "main" [] [(1, .heap 128 none false), (2, .heap 128 none true)]]) (some 128)) == "accepted"
-- Two transient blocks, the first used after the second.
#guard rule (run (t_s13 true) ((t_m13 true).replace (t_bump 1 2) "        v1.i256 = evm_mload 64.i256;\n")
  (rec1 160 [fr "main" [] [(1, .heap 128 none false), (2, .heap 128 none false)]]) (some 128)) == "S7"

-- A pointer to the block stored as data, so that it could be loaded after an allocation: S3.
def t_s14 : String := "
func private %main() {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        mstore v1 v1 *i256;
        evm_stop;
}
"
def t_m14 : String := "
func private %main() {
    block0:
        v0.i256 = evm_mload 64.i256;
        evm_mstore v0 v0;
        evm_stop;
}
"
#guard rule (run t_s14 t_m14 (rec1 160 [fr "main" [] [(1, .heap 128 none false)]]) (some 128)) == "S3"

-- Passed to a function that only stores through it: accepted.  Passed to one that t_allocates: S7
-- (A2: the callee's footprint holds the heap region).
def t_s15 (callee : String) : String :=
  "\nfunc private %g(v0.*i256) {\n    block0:\n" ++ callee ++ "        return;\n}\n\n" ++
  "func private %main() {\n    block0:\n        v1.*i256 = evm_malloc 32.i256;\n" ++
  "        call %g v1;\n        mstore v1 3.i256 i256;\n        evm_stop;\n}\n"
def t_m15 (callee : String) : String :=
  "\nfunc private %g(v0.i256) {\n    block0:\n" ++ callee ++ "        return;\n}\n\n" ++
  "func private %main() {\n    block0:\n        v0.i256 = evm_mload 64.i256;\n" ++
  "        call %g v0;\n        evm_mstore v0 3.i256;\n        evm_stop;\n}\n"
def t_storeThrough := "        mstore v0 1.i256 i256;\n"
def t_storeThroughM := "        evm_mstore v0 1.i256;\n"
def t_allocates := "        v1.*i256 = evm_malloc 32.i256;\n"
def t_allocatesM := t_bump 1 2
def t_r15 (gm : List (Nat × Malloc)) : Record :=
  rec1 160 [fr "g" [] gm, fr "main" [] [(1, .heap 128 none false)]]
#guard rule (run (t_s15 t_storeThrough) (t_m15 t_storeThroughM) (t_r15 []) (some 128)) == "accepted"
#guard rule (run (t_s15 t_allocates) (t_m15 t_allocatesM) (t_r15 [(1, .heap 128 none true)]) (some 128)) == "S7"
-- Live across the call without being passed to it.
def t_s16 : String := "
func private %g() {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        return;
}

func private %main() {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        call %g;
        mstore v1 3.i256 i256;
        evm_stop;
}
"
def t_m16 : String := "
func private %g() {
    block0:
        v0.i256 = evm_mload 64.i256;
        v1.i256 = add v0 32.i256;
        evm_mstore 64.i256 v1;
        return;
}

func private %main() {
    block0:
        v0.i256 = evm_mload 64.i256;
        call %g;
        evm_mstore v0 3.i256;
        evm_stop;
}
"
#guard rule (run t_s16 t_m16 (t_r15 [(1, .heap 128 none true)]) (some 128)) == "S7"
-- Not live after the call: accepted.
#guard rule (run (t_s16.replace "        mstore v1 3.i256 i256;\n" "") (t_m16.replace "        evm_mstore v0 3.i256;\n" "")
  (t_r15 [(1, .heap 128 none true)]) (some 128)) == "accepted"

-- Live across a loop's back edge that t_allocates: the phi carries the previous iteration's block.
def t_s17 : String := "
func private %main() {
    block0:
        v9.*i256 = evm_malloc 32.i256;
        jump block1;

    block1:
        v1.*i256 = phi (v9 block0) (v2 block1);
        v2.*i256 = evm_malloc 32.i256;
        mstore v1 2.i256 i256;
        v3.i256 = evm_calldata_size;
        br v3 block1 block2;

    block2:
        evm_stop;
}
"
def t_m17 : String := "
func private %main() {
    block0:
        v0.i256 = evm_mload 64.i256;
        jump block1;

    block1:
        v1.i256 = phi (v0 block0) (v2 block1);
        v2.i256 = evm_mload 64.i256;
        evm_mstore v1 2.i256;
        v3.i256 = evm_calldata_size;
        br v3 block1 block2;

    block2:
        evm_stop;
}
"
#guard rule (run t_s17 t_m17 (rec1 160 [fr "main" [] [(9, .heap 128 none false), (2, .heap 128 none false)]]) (some 128)) == "S7"
-- A block allocated in the loop and dead at its back edge: accepted.
def t_s18 : String := "
func private %main() {
    block0:
        jump block1;

    block1:
        v2.*i256 = evm_malloc 32.i256;
        mstore v2 2.i256 i256;
        v3.i256 = evm_calldata_size;
        br v3 block1 block2;

    block2:
        evm_stop;
}
"
def t_m18 : String := "
func private %main() {
    block0:
        jump block1;

    block1:
        v2.i256 = evm_mload 64.i256;
        evm_mstore v2 2.i256;
        v3.i256 = evm_calldata_size;
        br v3 block1 block2;

    block2:
        evm_stop;
}
"
#guard rule (run t_s18 t_m18 (rec1 160 [fr "main" [] [(2, .heap 128 none false)]]) (some 128)) == "accepted"

/-! ### S8 (an `alloca` at address 0) -/

def s9 (uses : String) : String := s!"
func private %main() \{
    block0:
        v1.*i256 = alloca i256;
        v2.i256 = ptr_to_int v1 i256;
{uses}        evm_stop;
}
"
def m9 (uses : String) : String := s!"
func private %main() \{
    block0:
{uses}        evm_stop;
}
"
def r9 : Record := rec1 0 [fr "main" [(1, .scratch 0)]]
-- Only as an address: accepted.
#guard rule (run (s9 "        mstore v1 1.i256 i256;\n") (m9 "        evm_mstore 0.i256 1.i256;\n") r9) == "accepted"
-- Attack 10: a null test of the address.
#guard rule (run (s9 "        v3.i1 = is_zero v2;\n") (m9 "        v0.i256 = is_zero 0.i256;\n") r9) == "S8"
-- Attack 16: `sub 0 p`.
#guard rule (run (s9 "        v3.i256 = sub 0.i256 v2;\n") (m9 "        v0.i256 = sub 0.i256 0.i256;\n") r9) == "S8"
-- Attack 17: `add p p`.
#guard rule (run (s9 "        v3.i256 = add v2 v2;\n") (m9 "        v0.i256 = add 0.i256 0.i256;\n") r9) == "S8"
-- Attack 18: the address as the value of a store (S3 rejects it first).
#guard rule (run (s9 "        mstore v1 v2 i256;\n") (m9 "        evm_mstore 0.i256 0.i256;\n") r9) == "S3"
-- Attack 18 through `evm_mstore8`, which S3 allows: S8 rejects it.
#guard rule (run (s9 "        evm_mstore8 v1 v2;\n") (m9 "        evm_mstore8 0.i256 0.i256;\n") r9) == "S8"
-- Attack 19: a narrow `ptr_to_int`.
#guard rule (run (s9 "        v3.i1 = ptr_to_int v1 i1;\n") (m9 "        v0.i256 = and 0.i256 1.i256;\n") r9) == "S8"
-- The same null test with the `alloca` off 0 is no observation that matters: accepted.
#guard rule (run (s9 "        v3.i1 = is_zero v2;\n") (m9 "        v0.i256 = is_zero 160.i256;\n")
  (rec1 160 [fr "main" [(1, .scratch 0)]])) == "accepted"

-- A zero-length access reads no word (`range_zero`): a derived value at the address position of an
-- access of length 0 is no observation, whatever it is (a pointer into the word-0 block, one off its
-- end, an integer).  The corpus's shape: the encoder's `memzero (p + 4) 0`, a call's empty output at
-- `evm_malloc 0`, an event with no data.
#guard rule (run (s9 "        memzero v2 0.i256;\n")
  (m9 "        v0.i256 = evm_calldata_size;\n        evm_calldata_copy 0.i256 v0 0.i256;\n") r9) == "accepted"
#guard rule (run (s9 "        v3.i256 = add v2 4.i256;\n        memzero v3 0.i256;\n")
  (m9 "        v0.i256 = add 0.i256 4.i256;\n        v1.i256 = evm_calldata_size;\n        evm_calldata_copy v0 v1 0.i256;\n") r9) == "accepted"
#guard rule (run (s9 "        v3.i256 = add v2 1000.i256;\n        memzero v3 0.i256;\n")
  (m9 "        v0.i256 = add 0.i256 1000.i256;\n        v1.i256 = evm_calldata_size;\n        evm_calldata_copy v0 v1 0.i256;\n") r9) == "accepted"
#guard rule (run (s9 "        evm_log1 v2 0.i256 7.i256;\n")
  (m9 "        evm_log1 0.i256 0.i256 7.i256;\n") r9) == "accepted"
#guard rule (run (s9 "        v3.i256 = evm_call 1.i256 2.i256 0.i256 v2 0.i256 v2 0.i256;\n")
  (m9 "        v0.i256 = evm_call 1.i256 2.i256 0.i256 0.i256 0.i256 0.i256 0.i256;\n") r9) == "accepted"
#guard rule (run (s9 "        v3.i256 = evm_calldata_size;\n        evm_log1 v3 0.i256 7.i256;\n")
  (m9 "        v0.i256 = evm_calldata_size;\n        evm_log1 v0 0.i256 7.i256;\n") r9) == "accepted"
-- The same accesses at a length that is not an immediate zero, and an address that is observed
-- elsewhere in the statement (as the topic, the call's value, or the length), stay rejected.
#guard rule (run (s9 "        evm_log1 v2 0.i256 v2;\n")
  (m9 "        evm_log1 0.i256 0.i256 0.i256;\n") r9) == "S8"
#guard rule (run (s9 "        evm_log1 v2 32.i256 v2;\n")
  (m9 "        evm_log1 0.i256 32.i256 0.i256;\n") r9) == "S8"
#guard rule (run (s9 "        evm_log1 0.i256 v2 7.i256;\n")
  (m9 "        evm_log1 0.i256 0.i256 7.i256;\n") r9) == "S8"
#guard rule (run (s9 "        v3.i256 = evm_call 1.i256 2.i256 v2 v2 0.i256 v2 0.i256;\n")
  (m9 "        v0.i256 = evm_call 1.i256 2.i256 0.i256 0.i256 0.i256 0.i256 0.i256;\n") r9) == "S8"
#guard rule (run (s9 "        memzero v2 0.i256;\n        v3.i1 = is_zero v2;\n")
  (m9 "        v0.i256 = evm_calldata_size;\n        evm_calldata_copy 0.i256 v0 0.i256;\n        v1.i256 = is_zero 0.i256;\n") r9) == "S8"

-- The four shapes of the corpus's address-0 sections that S8 once refused, `-O1`: an empty call
-- output at `evm_malloc 0` (`reentrancy_mutex`'s `B`, three sections), an event with no data, a
-- delegate call with an empty output, and a zero-length `memzero` at a pointer into the word-0 block.
place_fixture mutexBO1Rt "Fe/Sonatina/Stage3/Place/Tests/MutexB.O1.sidecar.json" "runtime"
place_fixture eventZeroO1Rt "Fe/Sonatina/Stage3/Place/Tests/EventZeroProbe.O1.sidecar.json" "runtime"
place_fixture forwardO1Rt "Fe/Sonatina/Stage3/Place/Tests/ForwardProxy.O1.sidecar.json" "runtime"
place_fixture snapshotO1Rt "Fe/Sonatina/Stage3/Place/Tests/SnapshotProbe.O1.sidecar.json" "runtime"

example : check mutexBO1Rt.src mutexBO1Rt.low mutexBO1Rt.efp mutexBO1Rt.rec = true := by
  decide +kernel
example : check eventZeroO1Rt.src eventZeroO1Rt.low eventZeroO1Rt.efp eventZeroO1Rt.rec = true := by
  decide +kernel
example : check forwardO1Rt.src forwardO1Rt.low forwardO1Rt.efp forwardO1Rt.rec = true := by
  decide +kernel
example : check snapshotO1Rt.src snapshotO1Rt.low snapshotO1Rt.efp snapshotO1Rt.rec = true := by
  decide +kernel

/-! ### Translation and typing -/

-- An `i1` addition: H wraps at width 1, the machine at 256.
def s10 (op : String) : String := s!"
func private %main() \{
    block0:
        v1.i256 = evm_calldata_size;
        v2.i1 = is_zero v1;
        v3.i1 = {op} v2 v2;
        br v3 block1 block2;

    block1:
        evm_stop;

    block2:
        evm_invalid;
}
"
def m10 (op : String) : String := s!"
func private %main() \{
    block0:
        v0.i256 = evm_calldata_size;
        v1.i256 = is_zero v0;
        v2.i256 = {op} v1 v1;
        br v2 block1 block2;

    block1:
        evm_stop;

    block2:
        evm_invalid;
}
"
#guard rule (run (s10 "xor") (m10 "xor") (rec1 0 [])) == "accepted"
#guard rule (run (s10 "add") (m10 "add") (rec1 0 [])) == "translation"
-- A machine branch to the other block.
#guard rule (run (s10 "xor") ((m10 "xor").replace "br v2 block1 block2" "br v2 block2 block1") (rec1 0 [])) == "translation"
-- `ne` is lowered as `is_zero (eq …)`.
def s11 : String := "
func private %main() {
    block0:
        v1.i256 = evm_calldata_size;
        v2.i1 = ne v1 4.i256;
        br v2 block1 block2;

    block1:
        evm_stop;

    block2:
        evm_invalid;
}
"
def m11 : String := "
func private %main() {
    block0:
        v0.i256 = evm_calldata_size;
        v1.i256 = eq v0 4.i256;
        v2.i256 = is_zero v1;
        br v2 block1 block2;

    block1:
        evm_stop;

    block2:
        evm_invalid;
}
"
#guard rule (run s11 m11 (rec1 0 [])) == "accepted"
#guard rule (run s11 (m11.replace "is_zero v1" "is_zero v0") (rec1 0 [])) == "translation"
-- A default-less `br_table` (a miss on a word has no rule in H).
def s12 (dflt : String) : String := s!"
func private %main() \{
    block0:
        v1.i256 = evm_calldata_size;
        br_table v1 {dflt}(0.i256 block1) (1.i256 block2);

    block1:
        evm_stop;

    block2:
        evm_invalid;
}
"
def m12 : String := "
func private %main() {
    block0:
        v0.i256 = evm_calldata_size;
        br_table v0 block2 (0.i256 block1);

    block1:
        evm_stop;

    block2:
        evm_invalid;
}
"
#guard rule (run (s12 "") m12 (rec1 0 [])) == "translation"

/-! ## Review 25: unsound acceptances of the first checker

Each was accepted by the checker before the fix (checked once) and is rejected now. -/

-- C1: `sub p p` is an integer in H, and `add` of it and another block's pointer points there:
-- neither is a pointer into the terminal buffer.  M returns 99, H 42.
def c1s : String := "
func private %main() {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 42.i256 i256;
        v2.*i256 = evm_malloc 32.i256;
        mstore v2 99.i256 i256;
        v3.i256 = sub v2 v2;
        v4.i256 = ptr_to_int v1 i256;
        v5.i256 = add v3 v4;
        evm_return v5 32.i256;
}
"
def c1m : String := "
func private %main() {
    block0:
        evm_mstore 160.i256 42.i256;
        evm_mstore 160.i256 99.i256;
        v0.i256 = sub 160.i256 160.i256;
        v1.i256 = add v0 160.i256;
        evm_return v1 32.i256;
}
"
#guard rule (run c1s c1m (rec1 160 [fr "main" [(1, .scratch 0)] [(2, .fixed 160 .terminal)]])) == "S6"

-- C2: a machine value defined twice: the heap malloc's new free pointer in its base's id.
def c2s : String := "
func private %main() {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        v2.*i256 = evm_malloc 32.i256;
        mstore v1 42.i256 i256;
        mstore v2 99.i256 i256;
        v3.i256 = mload v1 i256;
        mstore v1 v3 i256;
        evm_return v1 32.i256;
}
"
def c2m : String := "
func private %main() {
    block0:
        v10.i256 = evm_mload 64.i256;
        v10.i256 = add v10 32.i256;
        evm_mstore 64.i256 v10;
        v11.i256 = evm_mload 64.i256;
        v12.i256 = add v11 32.i256;
        evm_mstore 64.i256 v12;
        evm_mstore v10 42.i256;
        evm_mstore v11 99.i256;
        v13.i256 = evm_mload v10;
        evm_mstore v10 v13;
        evm_return v10 32.i256;
}
"
#guard rule (run c2s c2m (rec1 160 [fr "main" [] [(1, .heap 160 none true), (2, .heap 160 none true)]])
  (some 160)) == "translation"
-- C2: two machine parameters of one id.
def c2ps : String := "
func private %f(v1.i256, v2.i256) -> i256 {
    block0:
        return v1;
}

func private %main() {
    block0:
        v1.i256 = call %f 42.i256 99.i256;
        v2.*i256 = alloca i256;
        mstore v2 v1 i256;
        evm_return v2 32.i256;
}
"
def c2pm : String := "
func private %f(v0.i256, v0.i256) -> i256 {
    block0:
        return v0;
}

func private %main() {
    block0:
        v0.i256 = call %f 42.i256 99.i256;
        evm_mstore 160.i256 v0;
        evm_return 160.i256 32.i256;
}
"
#guard rule (run c2ps c2pm (rec1 160 [fr "f", fr "main" [(2, .scratch 0)]])) == "translation"

-- C4: a source value defined twice: the second `alloca v1`, of no bytes, hides the first's range
-- from S7.
def c4s : String := "
func private %main() {
    block0:
        v1.*i256 = alloca i256;
        v2.*i256 = bitcast v1 *i256;
        v1.*[i256; 0] = alloca [i256; 0];
        v3.*i256 = alloca i256;
        mstore v2 42.i256 i256;
        mstore v3 99.i256 i256;
        v4.i256 = mload v2 i256;
        v5.*i256 = alloca i256;
        mstore v5 v4 i256;
        evm_return v5 32.i256;
}
"
def c4m : String := "
func private %main() {
    block0:
        evm_mstore 160.i256 42.i256;
        evm_mstore 160.i256 99.i256;
        v0.i256 = evm_mload 160.i256;
        evm_mstore 192.i256 v0;
        evm_return 192.i256 32.i256;
}
"
#guard rule (run c4s c4m (rec1 160 [fr "main" [(1, .scratch 0), (3, .scratch 0), (5, .scratch 1)]])) == "translation"

-- C5a: two source blocks of one id: the reader rejects the text (the checks used to read the second,
-- H ran the first).
def c5as : String := "
func private %main() {
    block0:
        v1.*i256 = alloca i256;
        v5.*i256 = alloca i256;
        mstore v1 42.i256 i256;
        jump block1;

    block1:
        v10.*i256 = bitcast v1 *i256;
        v11.*i256 = bitcast v1 *i256;
        v12.*i256 = bitcast v1 *i256;
        v13.*i256 = bitcast v1 *i256;
        v3.*i256 = alloca i256;
        mstore v3 99.i256 i256;
        v4.i256 = mload v1 i256;
        mstore v5 v4 i256;
        evm_return v5 32.i256;

    block1:
        mstore v1 99.i256 i256;
        v6.i256 = mload v1 i256;
        mstore v5 v6 i256;
        evm_return v5 32.i256;
}
"
def c5am : String := "
func private %main() {
    block0:
        evm_mstore 160.i256 42.i256;
        jump block1;

    block1:
        evm_mstore 160.i256 99.i256;
        v0.i256 = evm_mload 160.i256;
        evm_mstore 192.i256 v0;
        evm_return 192.i256 32.i256;
}
"
#guard run c5as c5am (rec1 160 [{ fr "main" [(1, .scratch 0), (3, .scratch 0), (5, .scratch 1)] with
  blockMap := some [(0, 0), (1, 1)] }]) == some "source: function main: a block twice"
-- The same text with the second block renamed reads.
#guard (H.Parse.parseModule (c5as.replace "    block1:\n        mstore v1 99" "    block2:\n        mstore v1 99")).toOption.isSome

-- C5b: two source blocks mapped to one machine block: the machine takes a phi's operand from it
-- on an edge H's phi has none for.
def c5bs : String := "
func private %main() {
    block0:
        v1.i256 = evm_calldata_size;
        br v1 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v2.i256 = phi (42.i256 block1);
        v3.*i256 = alloca i256;
        mstore v3 v2 i256;
        evm_return v3 32.i256;
}
"
def c5bm : String := "
func private %main() {
    block0:
        v0.i256 = evm_calldata_size;
        br v0 block1 block1;

    block1:
        jump block2;

    block2:
        v1.i256 = phi (42.i256 block1);
        evm_mstore 160.i256 v1;
        evm_return 160.i256 32.i256;
}
"
#guard rule (run c5bs c5bm (rec1 160 [{ fr "main" [(3, .scratch 0)] with
  blockMap := some [(0, 0), (1, 1), (2, 1), (3, 2)] }])) == "translation"

-- H1: a symbol offset of `2 ^ 256`: H is stuck binding it, the machine wraps it to 0.
def h1s : String := "
func private %main() {
    block0:
        v1.i256 = sym_addr &big;
        v2.*i256 = alloca i256;
        mstore v2 v1 i256;
        evm_return v2 32.i256;
}
"
def h1m : String := "
func private %main() {
    block0:
        v0.i256 = sym_addr &big;
        evm_mstore 160.i256 v0;
        evm_return 160.i256 32.i256;
}
"
#guard rule (runSyms [("&big", 2 ^ 256, 0)] h1s h1m (rec1 160 [fr "main" [(2, .scratch 0)]])) == "translation"
#guard rule (runSyms [("&big", 2 ^ 255, 0)] h1s h1m (rec1 160 [fr "main" [(2, .scratch 0)]])) == "accepted"

-- H2: `int_to_ptr` to an integer type reads the address word (1 in H, 0 in the machine).
#guard rule (run (s9 "        v3.i1 = int_to_ptr v1 i1;\n") (m9 "        v0.i256 = and 0.i256 1.i256;\n") r9) == "S8"

-- M1: a clamp diamond whose two arms are one block: the machine's phi always takes the first
-- operand.
def m1s : String := "
func private %main() {
    block0:
        v1.*i256 = evm_malloc 32.i256;
        mstore v1 7.i256 i256;
        evm_return v1 32.i256;
}
"
def m1m : String := "
func private %main() {
    block0:
        v0.i256 = evm_mload 64.i256;
        v1.i256 = gt v0 255.i256;
        br v1 block1 block1;

    block1:
        jump block2;

    block2:
        v2.i256 = phi (v0 block1) (256.i256 block1);
        v3.i256 = add v2 32.i256;
        evm_mstore 64.i256 v3;
        evm_mstore v2 7.i256;
        evm_return v2 32.i256;
}
"
#guard rule (run m1s m1m (rec1 160 [fr "main" [] [(1, .heap 256 none true)]]) (some 128)) == "translation"

-- M2: a `br_table` case on the terminal buffer's address.
def m2s : String := "
func private %main() {
    block0:
        v1.*i256 = evm_malloc 64.i256;
        mstore v1 7.i256 i256;
        v2.i256 = ptr_to_int v1 i256;
        br_table 5.i256 block1 (v2 block2);

    block1:
        evm_revert v1 32.i256;

    block2:
        evm_revert v1 32.i256;
}
"
def m2m : String := "
func private %main() {
    block0:
        evm_mstore 512.i256 7.i256;
        br_table 5.i256 block1 (512.i256 block2);

    block1:
        evm_revert 512.i256 32.i256;

    block2:
        evm_revert 512.i256 32.i256;
}
"
#guard rule (run m2s m2m r8) == "S6"

-- L1: two placements for one `alloca`.
#guard rule (run s1 m1 (rec1 160 [fr "main" [(1, .scratch 0), (1, .scratch 1)]])) == "S2"

/-! ## Session 3: conditions the simulation lemmas need

Each was accepted by the checker before the change (checked once) and is rejected now. -/

/-- `run` with a value-map certificate the inference cannot find. -/
def runVm (src mach : String) (r : Record) (vmc : List (Nat × Operand)) : Option String :=
  match H.Parse.parseModule src, Fe.Sonatina.Parse.parseModule mach with
  | .ok hm, .ok mm =>
    let s : HSection := ⟨hm, "main", [(".", 0, 0)]⟩
    let r1 := r.withHints s mm
    diagnose s mm none { r1 with funcs := r1.funcs.map fun fr => { fr with vmCert := some vmc } }
  | .error e, _ => some s!"source: {e}"
  | _, .error e => some s!"machine: {e}"

-- T1: a statement that reads its own result (here in a block no run reaches).  A template reads
-- its operands' machine values after some of its statements (`gep`, `evm_malloc`), so the
-- simulation needs operands other than the result.
def t1s : String := "
func private %main() {
    block0:
        evm_stop;
    block1:
        v1.i256 = add v1 1.i256;
        jump block1;
}
"
def t1m : String := "
func private %main() {
    block0:
        evm_stop;
    block1:
        v0.i256 = add v0 1.i256;
        jump block1;
}
"
#guard rule (runVm t1s t1m (rec1 160 [fr "main"]) [(1, .var 0)]) == "translation"

/-! ## Session 4: conditions the simulation needs

Each was accepted by the checker before the change (checked once) and is rejected now. -/

-- T2: a source terminator that goes to a block the function does not have.  H has no rule for
-- it (`ExecBlocks` needs the block), while a record's block map sends the machine on.
def t2s : String := "
func private %main() {
    block0:
        jump block7;
}
"
def t2m : String := "
func private %main() {
    block0:
        jump block1;
    block1:
        evm_stop;
}
"
#guard rule (run t2s t2m (rec1 160 [{ fr "main" [] with
  blockMap := some [(0, 0), (7, 1)] }])) == "translation"

/-! ## `evm_revert_word` (decision 9.2)

The terminator against its expansion, `evm_mstore 0 C; evm_mstore 4 word; evm_revert 0 36` with
`C = sel · 2 ^ 224` (`revertWordOk`), and mutants a wrong lowering could produce, each with the
rule that rejects it. -/

/-- `Panic(0x11)`: `0x4e487b71` and 17. -/
def rws : String := "
func private %main() {
    block0:
        evm_revert_word 1313373041.i32 17.i256;
}
"
def rwm : String := "
func private %main() {
    block0:
        evm_mstore 0.i256 35408467139433450592217433187231851964531694900788300625387963629091585785856.i256;
        evm_mstore 4.i256 17.i256;
        evm_revert 0.i256 36.i256;
}
"
#guard rule (run rws rwm (rec1 160 [])) == "accepted"
-- The wrong selector constant (`0x4e487b72 << 224`).
#guard rule (run rws (rwm.replace "35408467139433450592217433187231851964531694900788300625387963629091585785856"
  "35408467166393397259368072981898867051551325574425445047928536110195196035072") (rec1 160 [])) == "translation"
-- The selector unshifted.
#guard rule (run rws (rwm.replace "35408467139433450592217433187231851964531694900788300625387963629091585785856"
  "1313373041") (rec1 160 [])) == "translation"
-- `mstore 4` of another value.
#guard rule (run rws (rwm.replace "evm_mstore 4.i256 17.i256" "evm_mstore 4.i256 18.i256") (rec1 160 [])) == "translation"
-- The stores in the other order (the selector word's zeros then overwrite the word's bytes).
#guard rule (run rws "
func private %main() {
    block0:
        evm_mstore 4.i256 17.i256;
        evm_mstore 0.i256 35408467139433450592217433187231851964531694900788300625387963629091585785856.i256;
        evm_revert 0.i256 36.i256;
}
" (rec1 160 [])) == "translation"
-- The second store at another offset.
#guard rule (run rws (rwm.replace "evm_mstore 4.i256" "evm_mstore 32.i256") (rec1 160 [])) == "translation"
-- Another revert length or offset; a return instead of the revert.
#guard rule (run rws (rwm.replace "evm_revert 0.i256 36.i256" "evm_revert 0.i256 32.i256") (rec1 160 [])) == "translation"
#guard rule (run rws (rwm.replace "evm_revert 0.i256 36.i256" "evm_revert 4.i256 36.i256") (rec1 160 [])) == "translation"
#guard rule (run rws (rwm.replace "evm_revert 0.i256 36.i256" "evm_return 0.i256 36.i256") (rec1 160 [])) == "translation"
-- A statement between the stores and the revert, or between the two stores.
#guard rule (run rws (rwm.replace "        evm_revert" "        evm_mstore 0.i256 0.i256;\n        evm_revert") (rec1 160 [])) == "translation"
#guard rule (run rws (rwm.replace "        evm_mstore 4" "        evm_mstore8 3.i256 0.i256;\n        evm_mstore 4") (rec1 160 [])) == "translation"
-- A store missing.
#guard rule (run rws (rwm.replace "        evm_mstore 4.i256 17.i256;\n" "") (rec1 160 [])) == "translation"
-- A selector of type `i256`, as EVM legalization writes it (corpus v9): accepted.
#guard rule (run (rws.replace "1313373041.i32" "1313373041.i256") rwm (rec1 160 [])) == "accepted"
-- A selector of another width (`i64`, `i8`): rejected (F9).
#guard rule (run (rws.replace "1313373041.i32" "1313373041.i64") rwm (rec1 160 [])) == "translation"
#guard rule (run (rws.replace "1313373041.i32" "113.i8") rwm (rec1 160 [])) == "translation"
-- An `i256` immediate of `2 ^ 32` or more: its high bits are dropped (`(v mod 2 ^ 32) · 2 ^ 224`,
-- `lower_revert_word`), so `2 ^ 32 + 0x4e487b71` gives Panic's constant: accepted.
#guard rule (run (rws.replace "1313373041.i32" "5608340337.i256") rwm (rec1 160 [])) == "accepted"
-- A machine immediate that keeps the high bits, `v · 2 ^ 224` (`2 ^ 256` more than Panic's
-- constant), is not an `i256` the reader reads: it takes no immediate out of the range of its type
-- (it used to reduce it modulo `2 ^ 256`, to the accepted word), so that mutant is unreadable.  A
-- wrong low word, the selector's high word (`1 · 2 ^ 224`): rejected; and so is a wrong word that
-- is Panic's constant times 1000 modulo `2 ^ 256`, as the writer prints it (signed).
#guard rule (run (rws.replace "1313373041.i32" "5608340337.i256")
  (rwm.replace "35408467139433450592217433187231851964531694900788300625387963629091585785856" "151200556376749646015788418195919759817801679566428864664845547637004715425792")
  (rec1 160 [])) == "machine"
#guard rule (run (rws.replace "1313373041.i32" "5608340337.i256")
  (rwm.replace "35408467139433450592217433187231851964531694900788300625387963629091585785856" "26959946667150639794667015087019630673637144422540572481103610249216")
  (rec1 160 [])) == "translation"
#guard rule (run (rws.replace "1313373041.i32" "5608340337.i256")
  (rwm.replace "35408467139433450592217433187231851964531694900788300625387963629091585785856" "-23912167185305207395288225426647838568920406897711970686057077329831883964416") (rec1 160 [])) == "translation"
-- `-1.i256`: the low four bytes are `0xffffffff`.
#guard rule (run (rws.replace "1313373041.i32" "-1.i256")
  (rwm.replace "35408467139433450592217433187231851964531694900788300625387963629091585785856" "-26959946667150639794667015087019630673637144422540572481103610249216")
  (rec1 160 [])) == "accepted"

/-- A computed selector (an `i32` truncated from a word) and word: the shift `shl 224 sel` before
    the first store. -/
def rwvs : String := "
func private %main() {
    block0:
        v1.i256 = evm_calldata_load 0.i256;
        v2.i32 = trunc v1 i32;
        evm_revert_word v2 v1;
}
"
def rwvm : String := "
func private %main() {
    block0:
        v1.i256 = evm_calldata_load 0.i256;
        v2.i256 = and v1 4294967295.i256;
        v3.i256 = shl 224.i256 v2;
        evm_mstore 0.i256 v3;
        evm_mstore 4.i256 v1;
        evm_revert 0.i256 36.i256;
}
"
#guard rule (run rwvs rwvm (rec1 160 [])) == "accepted"
-- A shift by another amount; no shift; the shifted word stored at 4.
#guard rule (run rwvs (rwvm.replace "shl 224.i256" "shl 192.i256") (rec1 160 [])) == "translation"
#guard rule (run rwvs (rwvm.replace "        v3.i256 = shl 224.i256 v2;\n" "" |>.replace "evm_mstore 0.i256 v3" "evm_mstore 0.i256 v2") (rec1 160 [])) == "translation"
#guard rule (run rwvs (rwvm.replace "evm_mstore 4.i256 v1" "evm_mstore 4.i256 v3") (rec1 160 [])) == "translation"
-- The shift's result redefines the word's machine value (distinct machine definitions).
#guard rule (run rwvs (rwvm.replace "v3.i256 = shl" "v1.i256 = shl" |>.replace "evm_mstore 0.i256 v3" "evm_mstore 0.i256 v1") (rec1 160 [])) == "translation"
-- A selector of type `i64`.
#guard rule (run (rwvs.replace "v2.i32 = trunc v1 i32" "v2.i64 = trunc v1 i64") (rwvm.replace "4294967295" "18446744073709551615") (rec1 160 [])) == "translation"

/-- The word a pointer to an `alloca` at `a`: its address word. -/
def rwps : String := "
func private %main() {
    block0:
        v1.*i256 = alloca i256;
        mstore v1 1.i256 i256;
        evm_revert_word 1313373041.i32 v1;
}
"
def rwpm (a : Nat) : String := s!"
func private %main() \{
    block0:
        evm_mstore {a}.i256 1.i256;
        evm_mstore 0.i256 35408467139433450592217433187231851964531694900788300625387963629091585785856.i256;
        evm_mstore 4.i256 {a}.i256;
        evm_revert 0.i256 36.i256;
}
"
-- Off address 0 the address word is observed as an `evm_sstore` value is: accepted.
#guard rule (run rwps (rwpm 160) (rec1 160 [fr "main" [(1, .scratch 0)]])) == "accepted"
-- At address 0 (address-0 mode), `word` is an observation of a derived value: S8.
#guard rule (run rwps (rwpm 0) (rec1 0 [fr "main" [(1, .scratch 0)]])) == "S8"
-- The same through the selector (an `i32` of the address, `ptr_to_int` narrowed): S8.
#guard rule (run "
func private %main() {
    block0:
        v1.*i256 = alloca i256;
        v2.i32 = ptr_to_int v1 i32;
        evm_revert_word v2 0.i256;
}
" "
func private %main() {
    block0:
        v2.i256 = and 0.i256 4294967295.i256;
        v3.i256 = shl 224.i256 v2;
        evm_mstore 0.i256 v3;
        evm_mstore 4.i256 0.i256;
        evm_revert 0.i256 36.i256;
}
" (rec1 0 [fr "main" [(1, .scratch 0)]])) == "S8"

-- After a terminal fixed buffer (rule S6): a memory-free terminal, allowed as `evm_return_code`
-- is; it reads no memory.
#guard rule (run (rws.replace "        evm_revert_word" "        v1.*i256 = evm_malloc 64.i256;\n        mstore v1 7.i256 i256;\n        evm_revert_word")
  (rwm.replace "        evm_mstore 0" "        evm_mstore 512.i256 7.i256;\n        evm_mstore 0") r8) == "accepted"

/-! ### Aggregates

H reads aggregates (`agg.make`, constant `extract_value`, aggregate `phi`, `mload` and `mstore`), but
Slice 1 certifies scalar H only.  The statement matcher `Lower.stmt` has no pattern for an aggregate
statement: whatever machine statements follow, it matches none, while the scalar `mload` and
`mstore` it matches with the same machine statements are accepted. -/

/-- A function of one struct `@p` of two words, values `v1` a pointer to it and `v2` a `@p`. -/
def aggCtx : FCtx where
  prec := rec1 160 []
  frec := fr "main"
  src := { (default : HModule) with structs := [("p", [.int 256, .int 256])] }
  symbols := []
  decls := (Steps.NatMap.empty.insert 1 (.ptr (.struct "p"))).insert 2 (.struct "p")
  bm := Steps.NatMap.empty
  mf := default

def aggVm : VM := (Steps.NatMap.empty.insert 1 (.imm 256 160)).insert 2 (.imm 256 160)

/-- The machine statements a legalization could give an `mload` or an `mstore`. -/
def aggMs : List Stmt :=
  [⟨[(10, .int 256)], .evm .mload [.imm 256 160]⟩, ⟨[], .evm .mstore [.imm 256 160, .imm 256 7]⟩]

def aggMatches (s : HStmt) : Bool := (stmt aggCtx false aggVm s 0 aggMs none).isSome

-- The scalar `mload` of a word is matched: the machine statement is consumed.
#guard aggMatches ⟨[(3, .int 256)], .base (.mload (.var 1) (.int 256))⟩
-- `agg.make`, with operands or a `zero.` field, with no fields; constant `extract_value`.
#guard !aggMatches ⟨[(3, .struct "p")], .aggMake (.struct "p") [.op (.imm 256 1), .op (.imm 256 2)]⟩
#guard !aggMatches ⟨[(3, .struct "p")], .aggMake (.struct "p") [.zero (.struct "p"), .op (.imm 256 2)]⟩
#guard !aggMatches ⟨[(3, .struct "e")], .aggMake (.struct "e") []⟩
#guard !aggMatches ⟨[(3, .int 256)], .extractConst (.var 2) 1⟩
#guard !aggMatches ⟨[(3, .struct "p")], .extractConst (.var 2) 0⟩
-- An aggregate `mload` and `mstore`, which the same machine statements would give a word access.
#guard !aggMatches ⟨[(3, .struct "p")], .base (.mload (.var 1) (.struct "p"))⟩
#guard !aggMatches ⟨[], .base (.mstore (.var 1) (.var 2) (.struct "p"))⟩
#guard !aggMatches ⟨[], .base (.mstore (.var 1) (.imm 256 7) (.struct "p"))⟩

end Fe.Sonatina.Stage3.Place.Tests
