import Fe.Sonatina.Steps.Dom
import Fe.Sonatina.Steps.Record

/-!
# Executable `noreturn` summary checks (`Summary.lean` split)

Pure executable definitions for `SummariesOk` and `cut`, split out from `Summary.lean` so
`Steps/ValidateCheck.lean` and `Steps/CfgCleanup.lean` do not import `Steps.Oracle`, `EVMLean`,
or `Mathlib`.
-/

namespace Fe.Sonatina.Steps

/-- The table claims that function `g` does not return: its first entry for `g` says so. -/
def noRet (O : Option (List Summary)) (g : String) : Bool :=
  ((O.getD []).find? (·.func == g)).any (·.noreturn)

/-- A statement that calls a function the table claims does not return. -/
def callsNoRet (O : Option (List Summary)) (s : Stmt) : Bool :=
  match s.inst with
  | .call g _ => noRet O g
  | _ => false

/-- The index of the block's first statement that calls a claimed-noreturn function. -/
def trimIdx (O : Option (List Summary)) (b : Block) : Option Nat := b.body.findIdx? (callsNoRet O)

/-- The block is cut by a call to a claimed-noreturn function. -/
def cut (O : Option (List Summary)) (b : Block) : Bool := (trimIdx O b).isSome

/-- Where a block goes once paths are cut at calls to claimed-noreturn functions. -/
def liveSuccs (O : Option (List Summary)) (b : Block) : List Nat :=
  if cut O b then [] else b.term.succs

/-- The blocks reachable from the entry along `liveSuccs`, by a worklist. -/
def liveSet (O : Option (List Summary)) (f : Func) : NatMap Unit :=
  match f.blocks.head? with
  | none => .empty
  | some e =>
    let n := f.blocks.length
    reachAux (.ofList (f.blocks.map fun b => (b.id, (liveSuccs O b).eraseDups)))
      (4 * n * (n + 1) + 4) [e.id] .empty

def _root_.Fe.Sonatina.Term.isRet : Term → Bool
  | .ret _ => true
  | _ => false

/-- `f` does not return: from its entry, cutting paths at calls to claimed-noreturn functions,
    no block reached ends in `return` (on `liveSet`, checked closed). -/
def noRetOk (O : Option (List Summary)) (f : Func) : Bool :=
  match f.blocks.head? with
  | none => true
  | some e =>
    let R := liveSet O f
    (R.find? e.id).isSome && f.blocks.all fun b => (R.find? b.id).isNone || cut O b ||
      (!b.term.isRet && b.term.succs.all fun s => (R.find? s).isSome)

/-- Every function of `M` the table claims does not return passes `noRetOk`. -/
def SummariesOk (O : Option (List Summary)) (M : Module) : Bool :=
  M.funcs.all fun f => !noRet O f.name || noRetOk O f

end Fe.Sonatina.Steps
