import Fe.Sonatina.Link2.DynStringCheck
import Fe.Sonatina.Link2.Read

/-!
# Unit test for Link 2 M5b Phase 1 `DynString` structural checkers on real `-O1 --verified` `WETH9` artifacts

Run with:
`lake lean scripts/DynStringCheckTest.lean -- --run scripts/DynStringCheckTest.lean`
-/

open Lean Fe.IR Fe.Link2 Fe.Link2.Events Fe.Link2.DynString Fe.Sonatina.H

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

def testWeth9Dir (label : String) (dir : System.FilePath) : IO Bool := do
  IO.println s!"=== Testing {label} M5b DynString Checkers ({dir}) ==="
  let (P, keys, M, symToKey) ← loadContract dir "WETH9"
  let lookupFid := fun sym => symToKey.get? sym |>.bind keys.get?
  let mut allOk := true

  -- 1. String literal `const value` allocations in `__WETH9_init`
  match lookupFid "__WETH9_init" with
  | none =>
    allOk := (← checkOne "dynStringInitLiteralsOk __WETH9_init (missing fid)" false) && allOk
  | some fid =>
    match dynStringInitLiteralsOk P M "__WETH9_init" fid with
    | some lits =>
      let ok := lits == [("57726170706564204574686572", 13, 64), ("57455448", 4, 64)]
      allOk := (← checkOne s!"dynStringInitLiteralsOk __WETH9_init -> {repr lits}" ok) && allOk
    | none =>
      allOk := (← checkOne "dynStringInitLiteralsOk __WETH9_init" false) && allOk

  -- 2. `SolString::store` and `SolString::load`
  match lookupFid "store" with
  | none => allOk := (← checkOne "dynStringStoreOk store (missing fid)" false) && allOk
  | some fid =>
    match dynStringStoreOk P M "store" fid with
    | some (revU, _) =>
      allOk := (← checkOne s!"dynStringStoreOk store (revert={revU})" true) && allOk
    | none =>
      allOk := (← checkOne "dynStringStoreOk store" false) && allOk

  match lookupFid "load" with
  | none => allOk := (← checkOne "dynStringLoadOk load (missing fid)" false) && allOk
  | some fid =>
    match dynStringLoadOk P M "load" fid with
    | some (revU, _) =>
      allOk := (← checkOne s!"dynStringLoadOk load (revert={revU})" true) && allOk
    | none =>
      allOk := (← checkOne "dynStringLoadOk load" false) && allOk

  -- 3. `recv_Name` (`__WETH9_recv_0_0`) and `recv_Symbol` (`__WETH9_recv_0_7`)
  for (sym, expField) in [("__WETH9_recv_0_0", 0), ("__WETH9_recv_0_7", 1)] do
    match lookupFid sym with
    | none => allOk := (← checkOne s!"recvLoadDynStringOk {sym} (missing fid)" false) && allOk
    | some fid =>
      match recvLoadDynStringOk P M sym fid with
      | some (fidx, loadU, _) =>
        let ok := fidx == expField && loadU == "load"
        allOk := (← checkOne s!"recvLoadDynStringOk {sym} -> field={fidx} load={loadU}" ok) && allOk
      | none =>
        allOk := (← checkOne s!"recvLoadDynStringOk {sym}" false) && allOk

  -- 4. Dynamic ABI return (`return_value__g7f54`)
  match lookupFid "return_value__g7f54" with
  | none => allOk := (← checkOne "returnValueDynOk return_value__g7f54 (missing fid)" false) && allOk
  | some fid =>
    match returnValueDynOk P M "return_value__g7f54" fid with
    | some spec =>
      allOk := (← checkOne s!"returnValueDynOk return_value__g7f54 -> era={spec.encodeReturnAllocU} rb={spec.returnBytesU}" true) && allOk
    | none =>
      allOk := (← checkOne "returnValueDynOk return_value__g7f54" false) && allOk

  -- 5. Individual helper functions (storage, keccak, ABI tail, dynamic ABI encode, mutable objectRef)
  let helperChecks : List (String × (Program → HModule → String → FuncId → Bool)) := [
    ("keccak_words", keccakWords1Ok),
    ("array_data_slot", arrayDataSlotOk),
    ("wrapping_add", wrappingAddOk),
    ("impl_trait_Payload__locate", payloadLocateOk),
    ("leading_bytes", leadingBytesOk),
    ("word_count", wordCountOk),
    ("from", panicFromOk),
    ("stored_len", fun P U s f => (storedLenOk P U s f).isSome),
    ("impl_trait_MemSlice__word_at", memSliceWordAtOk),
    ("payload_word", payloadWordOk),
    ("alloc_bytes", DynString.allocBytesOk),
    ("round_up_words", roundUpWordsOk),
    ("mem_word_at", memWordAtOk),
    ("from_validated_abi_tail", fromValidatedAbiTailOk),
    ("from_abi_tail", fromAbiTailOk),
    ("encoded_size", dynStringEncodedSizeOk),
    ("impl_trait_DynString__payload_size", dynStringPayloadSizeOk),
    ("abi_field_size__g28fe", abiFieldSizeDynOk),
    ("abi_single_root_size__g28fe", abiSingleRootSizeDynOk),
    ("impl_AbiFrame__len", abiFrameLenOk),
    ("copy_raw", copyRawOk),
    ("copy", copySliceOk),
    ("copy_from", abiFrameCopyFromOk),
    ("impl_trait_DynString__encode__gf13e", dynStringEncodeOk),
    ("encode_field__g7f54", encodeFieldDynOk),
    ("encode_single_root_alloc__g7f54", encodeSingleRootAllocDynOk),
    ("encode_return_alloc__g7f54", encodeReturnAllocDynOk),
    ("return_data", returnDataOk),
    ("return_bytes", returnBytesOk),
    ("set", solWordSetOk),
    ("write", solSlotWriteOk),
    ("set_len", memBufferSetLenOk),
  ]
  for (sym, fn) in helperChecks do
    match lookupFid sym with
    | some fid =>
      allOk := (← checkOne s!"helper {sym}" (fn P M sym fid)) && allOk
    | none =>
      allOk := (← checkOne s!"helper {sym} (missing)" false) && allOk
  pure allOk

def main (args : List String) : IO UInt32 := do
  let some rootStr := args.head? <|> (← IO.getEnv "FE_LINK2_CORPUS")
    | throw <| IO.userError "no corpus: give its directory as the argument or in FE_LINK2_CORPUS"
  let root := System.FilePath.mk rootStr
  let mut targets : List (String × System.FilePath) := []
  if (← (root / "e2e-O1v" / "WETH9" / "WETH9.spec-ir.json").pathExists) then
    targets := targets ++ [("WETH9 (-O1 --verified)", root / "e2e-O1v" / "WETH9")]
  if (← (root / "top265-O0" / "WETH9" / "WETH9.spec-ir.json").pathExists) then
    targets := targets ++ [("WETH9 (top265-O0)", root / "top265-O0" / "WETH9")]
  if targets.isEmpty then
    if (← (root / "WETH9" / "WETH9.spec-ir.json").pathExists) then
      targets := [("WETH9", root / "WETH9")]
    else if (← (root / "WETH9.spec-ir.json").pathExists) then
      targets := [("WETH9", root)]
    else
      throw <| IO.userError s!"no WETH9 artifacts found under {root}"
  let mut allOk := true
  for (label, dir) in targets do
    allOk := (← testWeth9Dir label dir) && allOk
  if allOk then
    IO.println "\nALL M5b DYNSTRING CHECKER TESTS PASSED!"
    return 0
  else
    IO.println "\nSOME M5b DYNSTRING CHECKER TESTS FAILED!"
    return 1
