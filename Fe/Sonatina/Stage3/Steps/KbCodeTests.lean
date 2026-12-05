import Fe.Sonatina.Stage3.Steps.KbRangeTests

/-!
# Tests of the bound on the code in a constructor (`codeStep`, `Transfer.code`, `KbAlias.checkFunc`)

A constructor takes its arguments' length as `evm_code_size` less its own size (`sym_size .`), on the edge where the code is at least
that size, and masks it to 64 bits (`KbRangeTests.codeTail`).  Where the code is shorter than `2 ^ 64` bytes (`CodeFits`, a condition
of constructors only) its size is below `2 ^ 64` (`codeStep`), and the guarded difference makes the mask redundant.

Accepted: `checkFunc true` (a constructor's check), and the step with the function in the init section.  Refused: `checkFunc false`
and the step with the function in the runtime section (no bound on the code there), a mask narrower than the bound, and the edge of
the comparison the other way.
-/

namespace Fe.Sonatina.Stage3.Place.KbAlias.CodeTests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH Fe.Sonatina.Cfg.AdceH.Tests
open Fe.Sonatina.Stage3.Place.KbAlias.Tests (parses secOf funcOf pass24)
open Fe.Sonatina.Stage3.Place.KbAlias.RangeTests (codeTail codeTailPost)

/-! ## The claim -/

/-- `v10 = evm_code_size`. -/
def codeSize : HStmt := ⟨[(10, .int 256)], .base (.evm .codeSize [])⟩

-- every word without the bound, below `2 ^ 64` with it
#guard (stepFacts ⟨[], []⟩ codeSize).iv.lookup 10 == some Iv.word
#guard (codeStep ⟨[], []⟩ codeSize).iv.lookup 10 == some ⟨0, 2 ^ 64 - 1⟩
-- any other statement is `stepFacts`'s: the calldata size
#guard (codeStep ⟨[], []⟩ ⟨[(10, .int 256)], .base (.evm .calldataSize [])⟩).iv ==
  (stepFacts ⟨[], []⟩ ⟨[(10, .int 256)], .base (.evm .calldataSize [])⟩).iv

/-! ## The pair -/

/-- The check of a pair with the bound on the code (`codeFits`) or without, and its diagnostic. -/
def kb (codeFits : Bool) (pre post : String) : Bool × Option String :=
  let (s, g, f) := readMod [] pre
  (checkFunc codeFits s g [] f (readFn [] post).2, whyFunc codeFits s g [] f (readFn [] post).2)

def accepts (codeFits : Bool) (pre post : String) : Bool :=
  parses [] pre && parses [] post && match kb codeFits pre post with
    | (true, none) => true
    | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (codeFits : Bool) (pre post : String) : Bool :=
  parses [] pre && parses [] post && match kb codeFits pre post with
    | (false, some _) => true
    | r => dbgTrace s!"expected a refusal, got {repr r}" fun _ => false

-- the mask of the arguments' length is redundant where the code fits
#guard accepts true codeTail codeTailPost
-- and not where the code may not fit
#guard refuses false codeTail codeTailPost
-- a mask narrower than the bound: the length may be `2 ^ 32` or more
#guard refuses true (codeTail.replace "18446744073709551615" "4294967295") codeTailPost
-- the edge the other way: the difference may wrap
#guard refuses true (codeTail.replace "br v11 block1 block2" "br v11 block2 block1")
  (codeTailPost.replace "br v11 block1 block2" "br v11 block2 block1")

/-! ## The step -/

-- the function in the constructor's section: accepted; in the runtime's: refused
#guard checkUpdate ⟨secOf [codeTailPost], secOf [codeTailPost]⟩ [] [] [funcOf codeTail] []
#guard !checkUpdate ⟨secOf [codeTailPost], secOf [codeTailPost]⟩ [] [] [] [funcOf codeTail]

-- the same through the frame's checker of `known_bits_simplify` (`Group.kbAliasAs`), with its diagnostic for the runtime
#guard Group.check Group.aggregatePasses (pass24 [⟨"known_bits_simplify", ⟨[funcOf codeTail], []⟩, {}⟩])
  ⟨secOf [codeTailPost], secOf [codeTailPost]⟩
#guard !Group.check Group.aggregatePasses (pass24 [⟨"known_bits_simplify", ⟨[], [funcOf codeTail]⟩, {}⟩])
  ⟨secOf [codeTailPost], secOf [codeTailPost]⟩
#guard (Group.why Group.aggregatePasses (pass24 [⟨"known_bits_simplify", ⟨[], [funcOf codeTail]⟩, {}⟩])
  ⟨secOf [codeTailPost], secOf [codeTailPost]⟩).any fun (p, s, _) => p == "known_bits_simplify" && s == "runtime"

end Fe.Sonatina.Stage3.Place.KbAlias.CodeTests
