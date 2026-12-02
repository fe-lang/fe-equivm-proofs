import Fe.Sonatina.H.Run
import Fe.Sonatina.H.Parse

/-!
# H on a function before and after the memory legalization

`lake lean scripts/AggRun.lean -- --run scripts/AggRun.lean SIDECAR…`: for each section of each
sidecar (version 9), build two modules from the section's `source_ir` header (everything before its
first function): `A`, with the `lowered` texts (before the memory legalization), and `B`, with, for
each function, its text after the last of the passes `legalize_edge_split`, `mem_legalize`,
`mem_cleanup`, `raw_memory_cleanup` that lists it.  Then run each function of `A` that has an
aggregate value and only integer parameters, from a few argument tuples and under two oracles
(blocks far apart; blocks at one address word), in `A` and in `B`, and compare the outcomes:
an integer result, the return data of a halt, or the kind of a halt.  `A` undefined (`ub`) allows
anything of `B`; a pointer result is not compared (its block id is the run's own).  Prints one line
per run that differs and one per function, then the totals.
-/

open Lean Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

def apart : Oracle := { addr := fun i => 2 ^ 200 * (i.id + 1), fresh := fun _ _ => 0xab }
def same : Oracle := { addr := fun _ => 0x80, fresh := fun _ _ => 0 }

def isAgg : Ty → Bool
  | .struct _ | .array .. => true
  | _ => false

/-- The function has an aggregate value: a statement result or a phi. -/
def usesAgg (f : HFunc) : Bool :=
  f.blocks.any fun b => b.body.any (·.dsts.any (isAgg ·.2)) || b.phis.any (isAgg ·.ty)

def showVal : H.Val → String
  | .int b n => s!"{n}:i{b}"
  | .ptr .. => "ptr"
  | .agg _ => "agg"

def finishOf (o : Oracle) (P : HSection) (name : String) (args : List H.Val) : String :=
  let I : ExecutionEnv := { (default : ExecutionEnv) with header.fork := .Osaka, perm := true }
  match runFunc P o I 20000 name args
      (H.State.init (World.init ((∅ : AccountMap).insert I.codeOwner default) default)) with
  | RRes.ok (vs, _) => s!"ok {vs.map showVal}"
  | .halt (.ends (.error (.stop d _))) _ => s!"return {d.toList}"
  | .halt (.ends (.error (.revert d))) _ => s!"revert {d.toList}"
  | .halt (.ends (.error .trap)) _ => "trap"
  | .halt (.ends (.error .oob)) _ => "oob"
  | .halt (.ends (.error .static)) _ => "static"
  | .halt (.ends _) _ => "ends"
  | .halt .ub _ => "ub"
  | .halt .exhausted _ => "exhausted"
  | .stuck _ => "stuck"
  | .diverge _ => "diverge"
  | .fuel => "fuel"
  | .badOracle w => s!"badOracle {w}"

/-- The argument tuples of a parameter list of integers. -/
def argsFor (ps : List (Nat × Ty)) : Option (List (List H.Val)) := do
  let bits ← ps.mapM fun | (_, .int b) => some b | _ => none
  let pick (k : Nat) (b : Nat) : H.Val :=
    match k with
    | 0 => .int b 0
    | 1 => .int b (1 % 2 ^ b)
    | 2 => .int b (7 % 2 ^ b)
    | 3 => .int b (2 ^ b - 1)
    | _ => .int b (2 ^ (b - 1))
  return (List.range 5).map (fun k => bits.map (pick k)) ++
    [bits.zipIdx.map fun (b, i) => pick ((i * 3 + 1) % 5) b]

structure Totals where
  funcs : Nat := 0
  changed : Nat := 0
  skipped : Nat := 0
  runs : Nat := 0
  equal : Nat := 0
  bothStuck : Nat := 0
  srcUb : Nat := 0
  differ : Nat := 0
  deriving Inhabited

def compareOutcomes (a b : String) : Bool :=
  a == b || (a.startsWith "stuck" && b.startsWith "stuck")

def main (paths : List String) : IO Unit := do
  let mut tot : Totals := {}
  for p in paths do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile p))
    for s in ← IO.ofExcept (json.getObjValAs? (Array Json) "sections") do
      let sec ← IO.ofExcept (s.getObjValAs? String "name")
      let low ← IO.ofExcept (s.getObjVal? "lowering")
      let src ← IO.ofExcept (low.getObjValAs? String "source_ir")
      let hdr := ((src.splitOn "\n").takeWhile (fun l => !l.startsWith "func" && !l.startsWith "global"))
      let pre ← IO.ofExcept (low.getObjVal? "pre_machine_steps")
      let lowered ← IO.ofExcept (pre.getObjValAs? (Array Json) "lowered")
      let mut textA : List (String × String) := []
      for f in lowered do
        textA := textA ++ [(← IO.ofExcept (f.getObjValAs? String "func"),
          ← IO.ofExcept (f.getObjValAs? String "text"))]
      let mut textB := textA
      for pass in ← IO.ofExcept (pre.getObjValAs? (Array Json) "passes") do
        let kind ← IO.ofExcept (pass.getObjValAs? String "kind")
        if ["legalize_edge_split", "mem_legalize", "mem_cleanup", "raw_memory_cleanup"].contains kind then
          for st in ← IO.ofExcept (pass.getObjValAs? (Array Json) "steps") do
            for fn in ← IO.ofExcept (st.getObjValAs? (Array Json) "funcs") do
              let o ← IO.ofExcept (fn.getObjVal? "out")
              let name ← IO.ofExcept (o.getObjValAs? String "func")
              let text ← IO.ofExcept (o.getObjValAs? String "text")
              textB := textB.map fun (n, t) => if n == name then (n, text) else (n, t)
      let build (ts : List (String × String)) : IO HSection := do
        let m ← IO.ofExcept (H.Parse.parseSectionModule ("\n".intercalate (hdr ++ ts.map (·.2))))
        return ⟨m, "", []⟩
      let A ← build textA
      let B ← build textB
      for f in A.module.funcs do
        if usesAgg f then
          let some tuples := argsFor f.params
            | tot := { tot with skipped := tot.skipped + 1 }
              IO.println s!"{p}\t{sec}\t{f.name}\tskipped (a parameter is not an integer)"
              continue
          let mut eq := 0
          let mut dif := 0
          let mut shown : List String := []
          for (oname, o) in [("apart", apart), ("same", same)] do
            for args in tuples do
              let a := finishOf o A f.name args
              let b := finishOf o B f.name args
              tot := { tot with runs := tot.runs + 1 }
              if a == "ub" then
                tot := { tot with srcUb := tot.srcUb + 1 }
                eq := eq + 1
                IO.println s!"A undefined\t{sec}\t{f.name}\t{oname}\t{args.map showVal}\tB: {b}"
              else if compareOutcomes a b then
                eq := eq + 1
                if a.startsWith "stuck" then tot := { tot with bothStuck := tot.bothStuck + 1 }
                else
                  tot := { tot with equal := tot.equal + 1 }
                  if shown.length < 2 then shown := shown ++ [s!"{oname} {args.map showVal}: {a}"]
              else
                dif := dif + 1
                tot := { tot with differ := tot.differ + 1 }
                IO.println s!"DIFFERS\t{p}\t{sec}\t{f.name}\t{oname}\t{args.map showVal}\tA: {a}\tB: {b}"
          let changed := B.module.func? f.name != some f
          tot := { tot with funcs := tot.funcs + 1, changed := tot.changed + (if changed then 1 else 0) }
          IO.println s!"{p}\t{sec}\t{f.name}\tchanged by the memory passes: {changed}\truns {eq + dif}, equal {eq}, differ {dif}\t{shown}"
  IO.println s!"# functions with an aggregate value run: {tot.funcs} ({tot.changed} changed by the memory passes), skipped: {tot.skipped}; runs: {tot.runs}: \
    equal and defined {tot.equal}, both stuck {tot.bothStuck}, A undefined {tot.srcUb}, differ {tot.differ}"
