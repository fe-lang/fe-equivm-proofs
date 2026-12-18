import Fe.Sonatina.Steps.Record
import Fe.Sonatina.Steps.Wf

/-!
# Machine-stage `const_call_args`: pure executable checker (sidecar version 17)

Checks one step of `StepKind.constCallArgs` on a machine module `M` against the section's `roots`:

* Exactly one function step `calleeStep` in `fs` has non-empty `facts.constArgs`; all other facts
  of `calleeStep` and all facts of every other function step in `fs` are empty.
* `callee := calleeStep.func` is NOT in `roots` (so no external entry point changes signature).
* `constArgs` has strictly increasing parameter indices `idx < fCallee.params.length`, each naming
  an integer parameter `(v, .int bits)` with `imm < 2 ^ bits`, and `fCallee.params` has distinct
  value ids, none of which is redefined by any phi or statement of `fCallee`.
* Every call `call callee args` across ALL functions of `M` (including self-calls in `fCallee`) has
  `args.length = fCallee.params.length` and passes the matching constant immediate at every
  specialized index (after substituting `fCallee`'s own specialized parameters inside `fCallee`).
* Every function of `M` is transformed deterministically: `fCallee` drops the specialized
  parameters and substitutes their immediates into all operands, and every call to `callee` drops
  the specialized arguments. Listed functions must equal their transformed outputs (and be well
  formed in the output module's signatures with matching instruction ids); unlisted functions must
  be unchanged by the transformation.
-/

namespace Fe.Sonatina.Steps.ConstCallArgs

open Fe.Sonatina Fe.Sonatina.Steps

/-- Check that a list of natural numbers is strictly increasing. -/
def strictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

/-- Drop elements whose 0-based indices appear in `idxs`. -/
def dropAt {α : Type} (idxs : List Nat) (xs : List α) : List α :=
  (xs.zipIdx).filterMap fun (x, i) => if idxs.contains i then none else some x

/-- Only `constArgs` may be non-empty in the callee's facts. -/
def onlyConstArgs (F : Schemas.StepFacts) : Bool :=
  F.knownBits.isEmpty && F.demanded.isNone && F.consts.isNone && F.deadEdges.isEmpty &&
    F.finiteLoops.isEmpty && F.gvn.isNone && F.unread.isEmpty && !F.constArgs.isEmpty

/-- Build the substitution `(paramVarId, Operand.imm bits imm)` for `fCallee` and `constArgs`,
    validating each `(idx, imm)` against `fCallee.params`. -/
def buildSub (params : List (Nat × Ty)) (ca : List (Nat × Nat)) : Option (List (Nat × Operand)) :=
  ca.mapM fun (idx, imm) =>
    match params[idx]? with
    | some (v, .int bits) => if imm < 2 ^ bits then some (v, .imm bits imm) else none
    | _ => none

/-- Substitute variables according to `sub`. -/
def substOp (sub : List (Nat × Operand)) : Operand → Operand
  | .var x => (sub.lookup x).getD (.var x)
  | o => o

/-- Check that a call's arguments `args` match `ca` after substituting `sub`. -/
def callArgsMatch (sub : List (Nat × Operand)) (params : List (Nat × Ty))
    (ca : List (Nat × Nat)) (args : List Operand) : Bool :=
  args.length == params.length &&
  ca.all fun (idx, imm) =>
    match params[idx]?, args[idx]? with
    | some (_, .int bits), some a => substOp sub a == .imm bits imm
    | _, _ => false

/-- Transform one statement under `(callee, params, ca, sub)`. Returns `none` if a call to
    `callee` does not satisfy `callArgsMatch`. -/
def xformStmt (callee : String) (params : List (Nat × Ty)) (ca : List (Nat × Nat))
    (sub : List (Nat × Operand)) (s : Stmt) : Option Stmt :=
  match s.inst with
  | .call g args =>
    if g == callee then
      if callArgsMatch sub params ca args then
        some { s with inst := .call g (dropAt (ca.map (·.1)) (args.map (substOp sub))) }
      else none
    else
      some (s.mapOps (substOp sub))
  | _ => some (s.mapOps (substOp sub))

/-- Transform one block under `(callee, params, ca, sub)`. -/
def xformBlock (callee : String) (params : List (Nat × Ty)) (ca : List (Nat × Nat))
    (sub : List (Nat × Operand)) (b : Block) : Option Block := do
  let phis' := b.phis.map fun φ => { φ with incoming := φ.incoming.map fun (o, p) => (substOp sub o, p) }
  let body' ← b.body.mapM (xformStmt callee params ca sub)
  let term' := b.term.mapOps (substOp sub)
  return ⟨b.id, phis', body', term'⟩

/-- Transform one function under `(callee, params, ca, ownSub)`. -/
def xformFunc (callee : String) (params : List (Nat × Ty)) (ca : List (Nat × Nat))
    (ownSub : List (Nat × Operand)) (f : Func) : Option Func := do
  let isCallee := f.name == callee
  let sub := if isCallee then ownSub else []
  let params' := if isCallee then dropAt (ca.map (·.1)) f.params else f.params
  let blocks' ← f.blocks.mapM (xformBlock callee params ca sub)
  return ⟨f.name, params', f.rets, blocks'⟩

/-- All value ids defined by phis or statements in `f`. -/
def bodyDefIds (f : Func) : List Nat :=
  f.blocks.flatMap fun b => b.phis.map (·.dst) ++ b.body.flatMap fun s => s.dsts.map (·.1)

/-- The specialized callee step of a `const_call_args` step, if unique. -/
def findCalleeStep (fs : List FuncStep) : Option FuncStep :=
  match fs.filter (fun s => !s.facts.constArgs.isEmpty) with
  | [c] => some c
  | _ => none

/-- Pure checker for one `const_call_args` step on module `M` with protected `roots` and `syms`. -/
def checkStep (roots : List String) (syms : List String) (M : Module) (fs : List FuncStep) : Bool :=
  if fs.isEmpty then true
  else
    match findCalleeStep fs with
    | none => false
    | some cs =>
      let callee := cs.func
      let ca := cs.facts.constArgs
      if roots.contains callee then false
      else if !onlyConstArgs cs.facts then false
      else if !strictlyInc (ca.map (·.1)) then false
      else if !decide ((fs.map (·.func)).Nodup) then false
      else if !fs.all (fun s => s.out.func.name == s.func && s.out.idsOk &&
          (s.func == callee || noFacts s.facts)) then false
      else
        match M.func? callee with
        | none => false
        | some fCallee =>
          if !decide ((fCallee.params.map (·.1)).Nodup) then false
          else
            match buildSub fCallee.params ca with
            | none => false
            | some sub =>
              let defs := bodyDefIds fCallee
              if !sub.all (fun (v, _) => !defs.contains v) then false
              else
                let outMod : Module := { M with funcs := M.funcs.map fun g =>
                  ((fs.map (·.out.func)).find? (·.name == g.name)).getD g }
                let outSig := outMod.sig
                fs.all (fun s => (M.func? s.func).isSome && s.out.wf outSig syms) &&
                M.funcs.all fun g =>
                  match xformFunc callee fCallee.params ca sub g with
                  | none => false
                  | some g' =>
                    match fs.find? (·.func == g.name) with
                    | some s => decide (s.out.func = g')
                    | none => decide (g' = g)

/-- Diagnostic reason why `checkStep` rejected, or `none` if it accepted. -/
def whyStep (roots : List String) (syms : List String) (M : Module) (fs : List FuncStep) :
    Option String :=
  if checkStep roots syms M fs then none
  else if fs.isEmpty then none
  else
    match findCalleeStep fs with
    | none => some "expected exactly one callee with const_args"
    | some cs =>
      let callee := cs.func
      let ca := cs.facts.constArgs
      if roots.contains callee then some s!"callee {callee} is a root"
      else if !onlyConstArgs cs.facts then some s!"callee {callee} has non-const_args facts"
      else if !strictlyInc (ca.map (·.1)) then some s!"callee {callee}: const_args not strictly increasing"
      else if !decide ((fs.map (·.func)).Nodup) then some "duplicate function in step"
      else
        match M.func? callee with
        | none => some s!"callee {callee} not in module"
        | some fCallee =>
          match buildSub fCallee.params ca with
          | none => some s!"callee {callee}: invalid const_args index or immediate"
          | some sub =>
            let defs := bodyDefIds fCallee
            if !sub.all (fun (v, _) => !defs.contains v) then
              some s!"callee {callee}: specialized parameter is redefined"
            else
              match M.funcs.findSome? fun g =>
                match xformFunc callee fCallee.params ca sub g with
                | none => some s!"{g.name}: call to {callee} does not match const_args"
                | some g' =>
                  match fs.find? (·.func == g.name) with
                  | some s => if s.out.func == g' then none else some s!"{g.name}: output differs from xform"
                  | none => if g' == g then none else some s!"{g.name}: unlisted function calls {callee}" with
              | some r => some r
              | none => some "output function failed wf or idsOk"

end Fe.Sonatina.Steps.ConstCallArgs
