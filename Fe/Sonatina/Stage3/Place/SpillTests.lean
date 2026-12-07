import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Place.SpillJoin

/-!
# Tests of the spill checks

`Probe` (`top265-O0/event_many_fields` of corpus v18, `-O0`): its runtime has one function with
memory spills.  Mutants of its placement record, source section, spill plan, footprint table and
step record, each rejected by the rule it attacks, evaluated natively: rule S9 (`ruleS9`) on a
reserve below `0x60`, a reserve that meets an `alloca`, `evm_return_code`, fixed spill slots (a
reserve that meets a fixed block or a terminal buffer: `Tests.lean`); `spillPlanOk` on a plan word
outside the reserve, two spilled values at one word,
and a call whose guarded word meets the callee's footprint; and `fpClosed` on a footprint without
the reserve.  Last, the case the corpus has none of: a section whose spills are all in registers or
the frame (`secNoSpills` false, the plan empty, no reserve word), which `implementsH_runtime` takes
down the unspilled path.
-/

namespace Fe.Sonatina.Stage3.Place.SpillTests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Fe.Sonatina.Stage3.Place

def probePath : String := "Fe/Sonatina/Stage3/Place/Tests/Probe.O0.sidecar.json"

/-- The lowered module and entry free pointer of section `name`. -/
def lowOf (s : Sidecar) (name : String) : Option (Module × Option Nat) :=
  ((s.asLowered.section? name).bind (·.lowering)).map fun l => (l.machine, l.entryFreePtr)

/-- Rule S9 of record `rec` against `src`. -/
def s9Of (src : HSection) (efp : Option Nat) (rec : Record) : Option String :=
  ruleS9 rec (placed src rec) (facts src rec (placed src rec)).ranges efp

/-- `diagnose` of the runtime section under record `rec`. -/
def diagOf (s : Sidecar) (hs : HSection) (rec : Record) : Option String :=
  match lowOf s "runtime" with
  | some (low, efp) => diagnose hs low efp rec
  | none => some "no lowering"

def expect (what : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"{what}")
  IO.println s!"ok: {what}"

/-- The function of `rec` with a spill reserve. -/
def spilledFn (rec : Record) : Option FuncRec := rec.funcs.find? (!·.reserves.isEmpty)

def mapFn (rec : Record) (name : String) (f : FuncRec → FuncRec) : Record :=
  { rec with funcs := rec.funcs.map fun fr => if fr.name == name then f fr else fr }

#eval show IO Unit from do
  let text ← IO.FS.readFile probePath
  let (s, h, rr, _) ← IO.ofExcept (slice1FixtureOf text)
  let some (low, efp) := lowOf s "runtime" | throw (IO.userError "no runtime lowering")
  let hs := h.runtime
  let some sp := spilledFn rr | throw (IO.userError "no spilled function")
  -- the record as it is
  expect "baseline: diagnose" ((diagOf s hs rr).isNone)
  expect "baseline: S9" ((s9Of hs efp rr).isNone)
  expect "baseline: one function has a reserve" ((rr.funcs.filter (!·.reserves.isEmpty)).length == 1)
  let startsS9 (what : String) (d : Option String) : IO Unit :=
    expect what ((d.getD "").startsWith "S9")
  -- a reserve below `0x60`
  startsS9 "reserve below 0x60" (s9Of hs efp { rr with arenaBase := 0 })
  -- a reserve that meets an `alloca`
  let some al := rr.funcs.find? (!·.allocas.isEmpty) | throw (IO.userError "no function with an alloca")
  let some (_, loc) := al.allocas.head? | throw (IO.userError "no alloca")
  let rAlloca := mapFn rr al.name fun fr => { fr with reserves := [(loc.word, loc.word + 1)] }
  startsS9 "reserve meets an alloca" (s9Of hs efp rAlloca)
  -- fixed slots: a slot word other than 0 and 32; the record's flag without slots; slots without
  -- the flag (the footprint certificate dropped, so that the footprints are computed with the slots)
  let rSlot (ws : List Nat) (flag : Bool) : Record :=
    { mapFn { rr with fixedSlots := flag } sp.name fun fr => { fr with slots := ws } with
      fpCert := none }
  startsS9 "slot word other than 0 and 32" (s9Of hs efp (rSlot [8] true))
  startsS9 "slot flag without slots" (s9Of hs efp { rr with fixedSlots := true })
  startsS9 "slots without the flag" (s9Of hs efp (rSlot [0] false))
  -- an extra slot word the plan does not use: rule S9 and the link accept it
  expect "extra unused slot word: S9" ((s9Of hs efp (rSlot [32] true)).isNone)
  expect "extra unused slot word: link" (spillLinkSec s hs "runtime" (rSlot [32] true))
  -- `evm_return_code` with a reserve
  let hsRet : HSection := { hs with module := { hs.module with funcs := hs.module.funcs.map fun f =>
    { f with blocks := f.blocks.map fun b => { b with term := .returnCode (.imm 256 0) (.imm 256 0) } } } }
  startsS9 "evm_return_code" (s9Of hsRet efp rr)
  -- the same mutants are rejected by `diagnose`, which also runs the rules before S9
  for (what, r) in [("rAlloca", rAlloca), ("fixedSlots", { rr with fixedSlots := true })] do
    expect s!"diagnose {what}" ((diagOf s hs r).isSome)
  expect "diagnose evm_return_code" ((match lowOf s "runtime" with
    | some (low, efp) => diagnose hsRet low efp rr
    | none => none).isSome)
  -- the plan against the record
  let res := resTable hs rr
  let sls := slotTable hs rr
  let fp := fpTable hs rr
  let m := s.machineOf "runtime"
  let plan := s.spillPlan "runtime"
  expect "baseline: plan" (spillPlanOk plan m res sls fp)
  expect "baseline: footprints" (fpClosed m res sls fp)
  expect "baseline: link" (spillLinkSec s hs "runtime" rr)
  -- a plan word outside its function's reserve
  expect "plan word outside the reserve" (!spillPlanOk (plan.map fun (n, p) =>
    (n, p.map fun x => { x with word := x.word + 1000000 })) m res sls fp)
  -- a plan word below 64 the record's slots omit
  expect "plan word not a slot" (!spillPlanOk (plan.map fun (n, p) =>
    (n, p.map fun x => { x with word := 32 })) m res sls fp)
  -- two spilled values at one word: a spill store onto a guarded word
  let w0 := (plan.head?.bind fun (_, p) => p.head?.map (·.word)).getD 0
  expect "spill store onto a guarded word" (!spillPlanOk (plan.map fun (n, p) =>
    (n, p.map fun x => { x with word := w0 })) m res sls fp)
  -- a call whose guarded word meets the callee's footprint
  let r0 := res.get sp.name
  expect "guarded word meets the callee's footprint" (!spillPlanOk plan m res sls
    (fp.map fun (n, rs) => (n, if n == sp.name then rs else rs ++ r0)))
  -- a footprint without the reserve
  expect "footprint without the reserve" (!fpClosed m res sls
    (fp.map fun (n, rs) => (n, if n == sp.name then [] else rs)))

-- The spills in the frame, not memory: `secNoSpills` is false, the plan is empty, the link has
-- nothing to check, and the join takes the unspilled path (`implementsH_runtime`).
#eval show IO Unit from do
  let text ← IO.FS.readFile probePath
  let (s, _, _, _) ← IO.ofExcept (slice1FixtureOf text)
  expect "memory spills before" (!s.secNoSpills "runtime" && !(s.spillPlan "runtime").isEmpty)
  let text' := text.replace "\"memory\":" "\"frame\":"
  expect "the mutation changes the text" (text' != text)
  let (s', h', rr', _) ← IO.ofExcept (slice1FixtureOf text')
  expect "spill records remain" (!s'.secNoSpills "runtime")
  expect "the plan names no word" ((s'.spillPlan "runtime").isEmpty)
  expect "the link is accepted" (spillLinkSec s' h'.runtime "runtime" rr')

end Fe.Sonatina.Stage3.Place.SpillTests
