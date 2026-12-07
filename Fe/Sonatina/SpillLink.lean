import Fe.Sonatina.Plan
import Fe.Sonatina.Steps.Record
import Fe.Sonatina.Steps.SlotWrite

/-!
# The link between a spill plan and the placement record

`ExecSp` (`SpillExec.lean`) runs the machine IR with arbitrary writes in each function's spill
reserve and fixed slots, and calls protect words of the caller's reserve and slots.  What ties the
instrumented run to it is decided here, on tables read from the placement record: for each function
name, its reserve and its footprint, as byte ranges, and its fixed slot words.

- `spillPlanOk`: each spilled word is a whole word of its function's reserve, or one of its slot
  words; a store at a slot word comes where a slot havoc may (`Func.slotStoresOk`); no spill store
  of the instrumented function hits a word its statement guards, and a statement that writes at an
  immediate address below `64` guards no slot word; at each call the guarded words miss the
  callee's footprint;
- `fpClosed`: each function's footprint holds its reserve, its slot words and each callee's
  footprint, and each callee has an entry in the table.
-/

namespace Fe.Sonatina

/-- A table of byte ranges by function name. -/
abbrev RangeTable := List (String × List (Nat × Nat))

/-- The entry of a table, empty if the name has none. -/
def RangeTable.get (t : RangeTable) (n : String) : List (Nat × Nat) := (t.lookup n).getD []

/-- A table of fixed slot words by function name. -/
abbrev SlotTable := List (String × List Nat)

/-- The entry of a table, empty if the name has none. -/
def SlotTable.get (t : SlotTable) (n : String) : List Nat := (t.lookup n).getD []

/-- The word at `w` lies in range `r`. -/
def wordIn (r : Nat × Nat) (w : Nat) : Bool := r.1 ≤ w && w + 32 ≤ r.2

/-- The word at `w` misses range `r`. -/
def wordMiss (r : Nat × Nat) (w : Nat) : Bool := r.2 ≤ w || w + 32 ≤ r.1

/-- The statements `L` of block `b` of the instrumented function `f`, with the words `ps` each
    statement guards (`runBodyG` takes the head of `ps` for the head of `L`): no spill store hits a
    word its statement guards, another statement that writes at an immediate address below `64`
    guards none of the slot words `sl` (`ExecSp` lets it change them), and at each call the words
    its statement guards miss the callee's footprint. -/
def Block.stmtsOk (f : Func) (words : List (Nat × Nat)) (sl : List Nat) (b : Block)
    (fp : RangeTable) : List Stmt → List (List Nat) → Bool
  | [], _ => true
  | s :: L, ps =>
    (match storedValue f words b s with
      | some (w, _) => (ps.headD []).all fun q => q + 32 ≤ w || w + 32 ≤ q
      | none => !s.slotWrite || (ps.headD []).all (!sl.contains ·)) &&
    (match s.inst with
      | .call g _ => (ps.headD []).all fun q => (fp.get g).all (wordMiss · q)
      | _ => true) &&
    Block.stmtsOk f words sl b fp L ps.tail

/-- The statements `Func.instrument` stores after statement `s`: its spilled results. -/
def stmtStores (words : List (Nat × Nat)) (s : Stmt) : List Stmt :=
  s.dsts.filterMap fun d => (words.lookup d.1).map (spillStore · (.var d.1))

/-- The stores at the end of a block that jumps to a block with spilled phis. -/
def edgeStores (f : Func) (words : List (Nat × Nat)) (b : Block) : List Stmt :=
  match b.term with
  | .jump d => match f.block? d with
    | some sb => sb.phis.filterMap fun phi =>
      match words.lookup phi.dst, phi.incoming.find? (·.2 == b.id) with
      | some w, some (.var v, _) => if v == phi.dst then none else some (spillStore w (.var v))
      | some w, some (.imm bits k, _) => some (spillStore w (.imm bits k))
      | _, _ => none
    | none => []
  | _ => []

/-- A spill store at one of the slot words `sl`. -/
def slotStore (sl : List Nat) (st : Stmt) : Bool :=
  match st.inst with
  | .evm .mstore [.imm _ a, _] => sl.contains a
  | _ => false

/-- The stores after the statements `ss` at the slot words `sl` come where a slot havoc may: no
    statement up to the one they follow writes at an immediate address below `64` (and `ok`: none
    before `ss`). -/
def slotStoresAt (words : List (Nat × Nat)) (sl : List Nat) : Bool → List Stmt → Bool
  | _, [] => true
  | ok, s :: ss =>
    (ok && !s.slotWrite || !(stmtStores words s).any (slotStore sl)) &&
      slotStoresAt words sl (ok && !s.slotWrite) ss

/-- The stores `Func.instrument` makes at the slot words `sl` come where `ExecSp` has a slot havoc:
    at the entry's start, after a statement no statement of its block up to which writes at an
    immediate address below `64`, and at the end of a block with no such write. -/
def Func.slotStoresOk (f : Func) (words : List (Nat × Nat)) (sl : List Nat) : Bool :=
  f.blocks.all fun b => slotStoresAt words sl true b.body &&
    (!b.body.any Stmt.slotWrite || !(edgeStores f words b).any (slotStore sl))

/-- Function `f` under its plan `p`, with reserve `res`, slot words `sl` and the footprints `fp`:
    each spilled word lies in the reserve or is a slot word, below `2 ^ 32`, the stores at slot
    words come where a slot havoc may, and each block of the instrumented function satisfies
    `Block.stmtsOk` under the guard the plan gives it. -/
def Func.spillOk (f : Func) (p : FuncPlan) (res : List (Nat × Nat)) (sl : List Nat)
    (fp : RangeTable) : Bool :=
  let fi := f.instrument p.words
  let G := p.guardOf fi
  p.all (fun sp => (res.any (wordIn · sp.word) || sl.contains sp.word) && sp.word + 32 < 2 ^ 32) &&
  f.slotStoresOk p.words sl &&
  fi.blocks.all fun b => Block.stmtsOk fi p.words sl b fp b.body ((G.lookup b.id).getD [])

/-- The spill plan is consistent with the reserves `res`, the slot words `slots` and the footprints
    `fp` of the functions of `m` it names. -/
def spillPlanOk (plan : SpillPlan) (m : Module) (res : RangeTable) (slots : SlotTable)
    (fp : RangeTable) : Bool :=
  plan.all fun (name, p) => match m.func? name with
    | some f => f.spillOk p (res.get name) (slots.get name) fp
    | none => false

/-- Each function of `m` and each function it calls has an entry in the footprint table, and a
    function's footprint holds its reserve, its slot words and its callees' footprints. -/
def fpClosed (m : Module) (res : RangeTable) (slots : SlotTable) (fp : RangeTable) : Bool :=
  m.funcs.all fun f =>
    (fp.lookup f.name).isSome && (res.get f.name).all ((fp.get f.name).contains ·) &&
    (slots.get f.name).all (fun x => (fp.get f.name).contains (x, x + 32)) &&
    f.blocks.all fun b => b.body.all fun s => match s.inst with
      | .call g _ => (fp.lookup g).isSome && (fp.get g).all ((fp.get f.name).contains ·)
      | _ => true

end Fe.Sonatina
