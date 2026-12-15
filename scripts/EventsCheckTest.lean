import Fe.Sonatina.Link2.EventsCheck
import Fe.Sonatina.Link2.Read

/-!
# Unit test for Link 2 M4 structural checkers on real `FeERC20` and `WETH9` artifacts

Run with:
`lake lean scripts/EventsCheckTest.lean -- --run scripts/EventsCheckTest.lean CORPUS` (or the corpus in `FE_LINK2_CORPUS`);
the landing stage `link2census` runs it.
-/

open Lean Fe.IR Fe.Link2 Fe.Link2.Events Fe.Sonatina.H

def loadContract (dir : System.FilePath) (name : String) :
    IO (Program × Std.HashMap String Nat × HModule × Std.HashMap String String) := do
  let libText ← IO.FS.readFile (dir / "spec-ir.library.json")
  let progText ← IO.FS.readFile (dir / s!"{name}.spec-ir.json")
  let sideText ← IO.FS.readFile (dir / s!"{name}.sidecar.json")
  let l2Text ← IO.FS.readFile (dir / s!"{name}.link2.json")
  let .ok linked := Program.link libText progText | throw <| IO.userError s!"spec-ir link failed for {name}"
  let .ok U := Fe.Sonatina.Stage3.Place.Select.moduleOfUnoptimized sideText
    | throw <| IO.userError s!"sidecar parse failed for {name}"
  let keys : Std.HashMap String Nat := linked.funcKeys.zipIdx.foldl (fun m (k, i) => m.insert k i) {}
  let .ok j := Json.parse l2Text | throw <| IO.userError s!"link2 json parse failed for {name}"
  let mut symToKey : Std.HashMap String String := {}
  for p in (j.getObjValD "plans").getArr?.toOption.getD #[] do
    if let .ok sym := p.getObjValAs? String "symbol" then
      if let .ok key := ((p.getObjValD "origin").getObjValD "body").getObjValAs? String "key" then
        symToKey := symToKey.insert sym key
  pure (linked.program, keys, U.module, symToKey)

def checkOne (label : String) (ok : Bool) : IO Bool := do
  IO.println s!"  [{if ok then "PASS" else "FAIL"}] {label}"
  pure ok

def testContract (label : String) (dir : System.FilePath) (name : String)
    (expectedEmits : List (String × Nat))
    (expectedWrappers : List String)
    (expectedLogs : List (String × Nat))
    (expectedAsserts : List (String × Nat × String)) : IO Bool := do
  IO.println s!"=== Testing {label} ({dir / name}) ==="
  let (P, keys, M, symToKey) ← loadContract dir name
  let mut allOk := true
  let lookupFid := fun sym => symToKey.get? sym |>.bind keys.get?
  -- Check Event::emit
  for (sym, expK) in expectedEmits do
    match lookupFid sym with
    | none =>
      allOk := (← checkOne s!"eventEmitOk {sym} (missing fid)" false) && allOk
    | some fid =>
      match eventEmitOk P M sym fid with
      | some spec =>
        let ok := spec.topicsCount == expK
        allOk := (← checkOne s!"eventEmitOk {sym} -> topics={spec.topicsCount} data={spec.dataArity} log={spec.logFnU}" ok) && allOk
      | none =>
        allOk := (← checkOne s!"eventEmitOk {sym}" false) && allOk
  -- Check Log::emit wrappers (emit__g*)
  for sym in expectedWrappers do
    match lookupFid sym with
    | none =>
      allOk := (← checkOne s!"logEmitWrapperOk {sym} (missing fid)" false) && allOk
    | some fid =>
      match logEmitWrapperOk P M sym fid with
      | some (eU, _) =>
        allOk := (← checkOne s!"logEmitWrapperOk {sym} -> {eU}" true) && allOk
      | none =>
        allOk := (← checkOne s!"logEmitWrapperOk {sym}" false) && allOk
  -- Check logK
  for (sym, k) in expectedLogs do
    match lookupFid sym with
    | none =>
      allOk := (← checkOne s!"logKOk {sym} (missing fid)" false) && allOk
    | some fid =>
      allOk := (← checkOne s!"logKOk(k={k}) {sym}" (logKOk P M k sym fid)) && allOk
  -- Check individual helper functions present in the contract
  let helperChecks : List (String × (Program → HModule → String → FuncId → Bool)) := [
    ("zero_bytes", zeroBytesOk),
    ("impl_MemBuffer__new", memBufferNewOk),
    ("new_uninit", Events.newUninitOk),
    ("ptr_offset", ptrOffsetOk),
    ("lib__abi__store_word", abiStoreWordOk),
    ("from_raw_parts", abiFrameFromRawPartsOk),
    ("slice", abiFrameSliceOk),
    ("tail", abiFrameTailOk),
    ("impl_AbiFrame__store_word", abiFrameStoreWordOk),
    ("impl_trait_u256__encode__gf13e", scalarEncodeOk),
    ("impl_trait_bool__encode__gf13e", scalarEncodeOk),
    ("encode_field__gac80", encodeFieldStaticOk),
    ("encode_field__g09ca", encodeFieldStaticOk),
    ("encode__gac80", fun P M s f => tupleEncodeOk P M s f 1),
    ("abi_payload_size__g900f", fun P M s f => abiPayloadSizeOk P M s f 1),
    ("impl_trait_____payload_size__ge513", fun P M s f => tuplePayloadSizeOk P M s f 1),
    ("encode_alloc__g727c", fun P M s f => encodeAllocOk P M s f 1),
    ("encode_abi_payload", fun P M s f => encodeAbiPayloadOk P M s f 1),
  ]
  for (sym, fn) in helperChecks do
    match lookupFid sym with
    | some fid =>
      allOk := (← checkOne s!"helper {sym}" (fn P M sym fid)) && allOk
    | none =>
      allOk := (← checkOne s!"helper {sym} (missing)" false) && allOk
  -- Check assert-with-message revert blocks
  for (fnSym, blkId, msg) in expectedAsserts do
    match M.func? fnSym |>.bind (·.block? blkId) with
    | some blk =>
      match assertMsgBlockOk msg blk with
      | some allocLen =>
        allOk := (← checkOne s!"assertMsgBlockOk {fnSym}.block{blkId} ({msg}) -> alloc={allocLen}" true) && allOk
      | none =>
        allOk := (← checkOne s!"assertMsgBlockOk {fnSym}.block{blkId} ({msg})" false) && allOk
    | none =>
      allOk := (← checkOne s!"assertMsgBlockOk {fnSym}.block{blkId} (missing block)" false) && allOk
  pure allOk

/-- The corpus: the first argument, or else the environment variable `FE_LINK2_CORPUS`: a directory with `top265-O0/` and
    `e2e-O1v/` (the landing tools' `LAND_CORPUS`). -/
def corpusRoot (args : List String) : IO System.FilePath := do
  let some root := args.head? <|> (← IO.getEnv "FE_LINK2_CORPUS")
    | throw <| IO.userError "no corpus: give its directory as the argument or in FE_LINK2_CORPUS"
  for d in ["top265-O0", "e2e-O1v"] do
    unless ← (System.FilePath.mk root / d).isDir do throw <| IO.userError s!"no directory {d} in the corpus {root}"
  return root

def main (args : List String) : IO UInt32 := do
  let root ← corpusRoot args
  let ok1 ← testContract "FeERC20 (-O1 --verified)"
    (root / "e2e-O1v" / "FeERC20")
    "FeERC20"
    [("impl_trait_Transfer__emit__gcd5c", 3), ("impl_trait_Approval__emit__gcd5c", 3)]
    ["emit__g870b", "emit__g217c"]
    [("log3", 3)]
    [("__FeERC20_recv_0_0", 3, "ERC20: insufficient balance"),
     ("__FeERC20_recv_0_2", 3, "ERC20: insufficient allowance"),
     ("__FeERC20_recv_0_2", 6, "ERC20: insufficient balance")]
  let ok2 ← testContract "WETH9 (corpus-v25)"
    (root / "top265-O0" / "WETH9")
    "WETH9"
    [("impl_trait_Deposit__emit__gcd5c", 2),
     ("impl_trait_Withdrawal__emit__gcd5c", 2),
     ("impl_trait_Transfer__emit__gcd5c", 3),
     ("impl_trait_Approval__emit__gcd5c", 3)]
    ["emit__gc7f3", "emit__g5ef1", "emit__g3878", "emit__g6953"]
    [("log2", 2), ("log3", 3)]
    []
  if ok1 && ok2 then
    IO.println "\nALL M4 CHECKER TESTS PASSED!"
    return 0
  else
    IO.println "\nSOME M4 CHECKER TESTS FAILED!"
    return 1
