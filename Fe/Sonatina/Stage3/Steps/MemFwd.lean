import Fe.Sonatina.Stage3.Steps.StoFwd

/-!
# Memory loads merged with an earlier load of the same address: the check (`load_store`, N0)

`load_store` replaces an `mload a ty` by the result of an earlier `mload a ty` of the same address operand when nothing between
them can change memory, in the same block or in the blocks before it: the module's object reads, lowered to loads through a
function's pointer parameters, read a field twice.  Nothing is assumed of the address (a parameter, a loaded pointer, an
allocation of the function): the two loads read the same cells because nothing writes a cell between them.  Along each block's
statements the check keeps **memory facts** (`MFact`): "a load of `ty` at the address operand `addr` gives the value of `val`".
It starts each block with the facts claimed at its entry (`Entry`), and

* `y = mload a ty`, at a value type (`Ty.value`: a scalar loaded as one 32-byte word), makes the fact `⟨a, ty, y⟩` if there is
  none at `(a, ty)`; a fact there makes the load forwardable to the fact's value;
* a statement that keeps the blocks of the state (`keep`: another load, or what `MemAvail.writeFree` admits: the pure
  instructions, the EVM operations that write no memory, address steps and reads) keeps them;
* anything else (a store, `memzero`, a copy into memory, an object store, a call, an allocation) kills every fact.

The facts are syntactic: two addresses are the same if their operands are equal (one SSA value, or one immediate); nothing is
known of which cells two different operands reach, so any write kills every fact.  A load's value is never a store's: a fact
is made only by a load.  The claims at a block's entry are checked, not trusted (`hintOk`, by `EntryHint.hintOk`): the entry
block claims none; each claim's address and value are in scope at the block's entry and no phi of it (`MFact.entryOk`); and each
claim is a fact at the end of every reachable predecessor, back edges included.  `memHint` finds the claims (untrusted).
`fwdList f f' R` lists the forwardable loads `f'` lacks, each with the value of the load that made the fact.
-/

namespace Fe.Sonatina.Stage3.Place.MemFwd

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- "A load of `ty` at the address operand `addr` gives the value of `val`", the result of an earlier load. -/
structure MFact where
  addr : Operand
  ty : Ty
  val : Nat
  deriving Repr, DecidableEq

/-- The fact is about a load of `ty` at `a`. -/
def MFact.at (φ : MFact) (a : Operand) (ty : Ty) : Bool := φ.addr == a && φ.ty == ty

/-- Instructions after which a load reads what it read before: a typed load, and what `MemAvail.writeFree` admits (no store,
    copy into memory, call or allocation). -/
def keep : HInst → Bool
  | .base (.mload ..) => true
  | i => MemAvail.writeFree i

/-- The facts after a statement. -/
def tr (F : List MFact) (s : HStmt) : List MFact :=
  match s.inst, s.dsts with
  | .base (.mload a ty), [(y, _)] => if Ty.value ty && !(F.any (·.at a ty)) then ⟨a, ty, y⟩ :: F else F
  | i, _ => if keep i then F else []

/-- The load's result and the value it is forwardable to. -/
def fwdAt (F : List MFact) (s : HStmt) : Option (Nat × Nat) :=
  match s.inst, s.dsts with
  | .base (.mload a ty), [(y, _)] => (F.find? (·.at a ty)).map fun φ => (y, φ.val)
  | _, _ => none

/-- The forwardable loads of a block's statements, from the facts `F`, that `rm` names (the loads the output lacks). -/
def scanBody (rm : Nat → Bool) : List MFact → List HStmt → List (Nat × Nat)
  | _, [] => []
  | F, s :: ss =>
    (match fwdAt F s with
      | some (y, v) => if rm y then [(y, v)] else []
      | none => []) ++ scanBody rm (tr F s) ss

/-! ## The facts at the entry of a block -/

/-- The fact's address and value are in scope at the entry of `blk`, and no phi of it. -/
def MFact.entryOk (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (blk : HBlock) (φ : MFact) : Bool :=
  StoFwd.entryOp D T blk φ.addr && MemAvail.inScopeAt D T blk φ.val

/-- The memory facts claimed at the entry of each block, after its phis. -/
abbrev Entry := EntryHint.Entry MFact

/-- Whether `f` contains any `mload` statement (if none, no memory-load fact can ever be generated). -/
def hasMload (f : HFunc) : Bool :=
  f.blocks.any fun b => b.body.any fun s => match s.inst with | .base (.mload ..) => true | _ => false

/-- `hintOk` reusing precomputed `DomScope` (`defs`, `dom`) and forward-pass `EntryHint.hintOkM`. -/
def hintOkWith (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (R : Entry) : Bool :=
  EntryHint.hintOkM tr (MFact.entryOk D T) f T.reach R

/-- The claims are inductive (`EntryHint.hintOk`): none at the entry block, each in scope at its block, and each a fact at the
    end of every reachable predecessor, back edges included. -/
def hintOk (f : HFunc) (R : Entry) : Bool :=
  let S := DomScope.of f
  hintOkWith f S.defs S.dom R

theorem hintOk_eq (f : HFunc) (R : Entry) :
    hintOk f R = EntryHint.hintOk tr (MFact.entryOk (Steps.defsOf f.skel) f.dom) f R :=
  EntryHint.hintOkM_eq tr (MFact.entryOk (Steps.defsOf f.skel) f.dom) f R

/-- `memHint` reusing a precomputed `DomScope`, returning `[]` immediately when `f` has no `mload`. -/
def memHintWith (f : HFunc) (S : DomScope) : Entry :=
  if !hasMload f then []
  else EntryHint.hintWith tr (MFact.entryOk S.defs S.dom) f S.dom.reach

/-- The checker's claims (untrusted: `hintOk` checks them). -/
def memHint (f : HFunc) : Entry :=
  if !hasMload f then []
  else memHintWith f (DomScope.of f)

/-- The forwardable loads of `f` that `f'` lacks, each block from the facts `R` claims at its entry, with the values. -/
def fwdList (f f' : HFunc) (R : Entry) : List (Nat × Operand) :=
  if !hasMload f then []
  else
    let ids := natSet f'.ids
    let rmM := Steps.NatMap.ofList R
    f.blocks.flatMap fun b =>
      (scanBody (fun y => !inSet ids y) ((rmM.find? b.id).getD []) b.body).map fun p => (p.1, .var p.2)

end Fe.Sonatina.Stage3.Place.MemFwd
