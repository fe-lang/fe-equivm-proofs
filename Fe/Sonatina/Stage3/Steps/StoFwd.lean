import Fe.Sonatina.Stage3.Steps.LsCover
import Fe.Sonatina.Cfg.EntryHint

/-!
# Storage loads forwarded: the check (`load_store`, E2 and E3)

`load_store` replaces an `evm_sload` (`evm_tload`) by the value a store of the same kind and slot, or an earlier load of the same
kind and slot, gave it, in the same block or in the blocks before it.  Along each block's statements the check keeps **storage
facts** (`SFact`): "a load of this kind at this slot operand gives the value of `val`".  It starts each block with the facts
claimed at its entry (`Entry`: none for E2 alone), and

* `evm_sstore a v` (`evm_tstore a v`) kills the facts of its kind whose slot is not provably another (`slotNe`: two `i256`
  immediates of different words), keeps the facts of the other kind (persistent and transient storage are two maps), and, if
  `stores` allows facts from stores and `v` is a word (`wordOp`: declared at `i256`, or an `i256` immediate), makes one;
* a load of a slot with no fact of its kind makes one, its own result (`i256`);
* a statement that writes no storage and runs no code (`quiet`: the pure instructions, memory accesses and allocations, the EVM
  reads) keeps them; every other statement (a call, a creation, `selfdestruct`, `gas`, a log, any instruction not listed) kills
  every fact.

The claims at a block's entry are checked, not trusted (`hintOk`, by `EntryHint.hintOk`): the entry block claims none; each
claim's slot and value are in scope at the block's entry and no phi of it (`SFact.entryOk`); and each claim is a fact at the end
of every reachable predecessor, back edges included, so a loop whose body stores the slot or calls kills the claim at its
header.  `stoHint` finds the claims (untrusted).

A load a fact matches, of an `i256` result, is **forwardable**: its uses may read the fact's value.  `fwdList f f' R` lists the
forwardable loads `f'` lacks, from the claims `R`.  The facts are syntactic: two slots are the same if their operands are equal
(one SSA value, or one immediate), so a fact never survives a store whose slot may equal its own.

With `stores = true` a store makes a fact; with `false` only loads do.  A store-to-load fact needs the account of the code owner
to exist in the world: `Fe.EVM.sstore` (`storeWord`) drops the write otherwise, and the load then reads 0.  So `LoadStore` uses
`false`, the facts `StoFwdSim.fwdSim` proves; `true` is kept for the hop that will assume the account.
-/

namespace Fe.Sonatina.Stage3.Place.StoFwd

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- A storage load: transient (`true`) or persistent, and the slot. -/
def loadOf : HInst → Option (Bool × Operand)
  | .base (.evm .sload [a]) => some (false, a)
  | .base (.evm .tload [a]) => some (true, a)
  | _ => none

/-- A storage store: transient (`true`) or persistent, the slot and the value. -/
def storeOf : HInst → Option (Bool × Operand × Operand)
  | .base (.evm .sstore [a, v]) => some (false, a, v)
  | .base (.evm .tstore [a, v]) => some (true, a, v)
  | _ => none

/-- Two slots that are provably different words: two `i256` immediates below `2 ^ 256` that differ. -/
def slotNe : Operand → Operand → Bool
  | .imm 256 a, .imm 256 b => decide (a < 2 ^ 256) && decide (b < 2 ^ 256) && a != b
  | _, _ => false

/-- An operand whose value is a word as a load gives it: declared at `i256`, or an `i256` immediate below `2 ^ 256`. -/
def wordOp (decls : List (Nat × Ty)) : Operand → Bool
  | .var x => decls.lookup x == some (.int 256)
  | .imm w n => w == 256 && decide (n < 2 ^ 256)

/-- Instructions that write no storage and run no code. -/
def quiet : HInst → Bool
  | .base (.evm op _) =>
    AdceH.evmReadOp op || op == .mload || op == .mstore || op == .mstore8 || op == .keccak256 || op == .mcopy ||
      op == .calldataCopy || op == .codeCopy || op == .returnDataCopy
  | .base (.mload ..) | .base (.mstore ..) | .base (.memzero ..) | .base (.alloca _) | .base (.malloc _) => true
  | i => MemAvail.writeFree i

/-- "A load of kind `tr` at `slot` gives the value of `val`"; `src` is whether a store made it. -/
structure SFact where
  tr : Bool
  slot : Operand
  val : Operand
  src : Bool
  deriving Repr, DecidableEq

/-- The fact is about a load of kind `t` at `a`. -/
def SFact.at (φ : SFact) (t : Bool) (a : Operand) : Bool := φ.tr == t && φ.slot == a

/-- The facts after a statement. -/
def tr (stores : Bool) (decls : List (Nat × Ty)) (F : List SFact) (s : HStmt) : List SFact :=
  match storeOf s.inst with
  | some (t, a, v) =>
    let F' := F.filter fun φ => φ.tr != t || slotNe φ.slot a
    if stores && wordOp decls a && wordOp decls v then ⟨t, a, v, true⟩ :: F' else F'
  | none =>
    match loadOf s.inst, s.dsts with
    | some (t, a), [(y, τ)] =>
      if τ == .int 256 && wordOp decls a && !(F.any (·.at t a)) then ⟨t, a, .var y, false⟩ :: F else F
    | some _, _ => F
    | none, _ => if quiet s.inst then F else []

/-- The value a load is forwardable to, with its result, and whether a store made the fact. -/
def fwdAt (F : List SFact) (s : HStmt) : Option (Nat × Operand × Bool) :=
  match loadOf s.inst, s.dsts with
  | some (t, a), [(y, τ)] => if τ == .int 256 then (F.find? (·.at t a)).map fun φ => (y, φ.val, φ.src) else none
  | _, _ => none

/-- The forwardable loads of a block's statements, from the facts `F`, that `rm` names (the loads the output lacks). -/
def scanBody (stores : Bool) (decls : List (Nat × Ty)) (rm : Nat → Bool) :
    List SFact → List HStmt → List (Nat × Operand × Bool)
  | _, [] => []
  | F, s :: ss =>
    (match fwdAt F s with
      | some (y, v, b) => if rm y then [(y, v, b)] else []
      | none => []) ++ scanBody stores decls rm (tr stores decls F s) ss

/-! ## The facts at the entry of a block -/

/-- An operand in scope at the entry of `blk` and no phi of it, or an immediate. -/
def entryOp (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (blk : HBlock) : Operand → Bool
  | .var x => MemAvail.inScopeAt D T blk x
  | .imm .. => true

/-- The fact's slot and value are in scope at the entry of `blk`, and no phi of it. -/
def SFact.entryOk (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (blk : HBlock) (φ : SFact) : Bool :=
  entryOp D T blk φ.slot && entryOp D T blk φ.val

/-- The storage facts claimed at the entry of each block, after its phis. -/
abbrev Entry := EntryHint.Entry SFact

/-- The claims are inductive (`EntryHint.hintOk`): none at the entry block, each in scope at its block, and each a fact at the
    end of every reachable predecessor, back edges included. -/
def hintOk (stores : Bool) (f : HFunc) (R : Entry) : Bool :=
  EntryHint.hintOk (tr stores f.decls) (SFact.entryOk (Steps.defsOf f.skel) f.dom) f R

/-- The checker's claims (untrusted: `hintOk` checks them). -/
def stoHint (stores : Bool) (f : HFunc) : Entry :=
  EntryHint.hint (tr stores f.decls) (SFact.entryOk (Steps.defsOf f.skel) f.dom) f

/-- The forwardable loads of `f` that `f'` lacks, each block from the facts `R` claims at its entry, with whether a store made
    the fact. -/
def fwdListB (stores : Bool) (f f' : HFunc) (R : Entry) : List (Nat × Operand × Bool) :=
  let ids := f'.ids
  f.blocks.flatMap fun b => scanBody stores f.decls (fun y => !ids.contains y) (EntryHint.get R b.id) b.body

/-- The forwardable loads of `f` that `f'` lacks, with their values. -/
def fwdList (stores : Bool) (f f' : HFunc) (R : Entry) : List (Nat × Operand) :=
  (fwdListB stores f f' R).map fun p => (p.1, p.2.1)

end Fe.Sonatina.Stage3.Place.StoFwd
