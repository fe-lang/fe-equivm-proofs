import Fe.Sonatina.Stage3.Steps.StoFwd

/-!
# Overwritten storage stores: the check (`load_store`, E2)

`load_store` removes an `evm_sstore a v` (`evm_tstore a v`) that a later store of the same kind to the same slot overwrites in
the same block.  `deadOk f f'` accepts `f'` when `f` is in strict SSA form (`hPre`) and `f'` is `f` with some statements removed
(block by block: the same name, parameters, return types, block ids, phis and terminators), each an `evm_sstore a v` or
`evm_tstore a v` with no results, its slot a word (`StoFwd.wordOp`) and its value declared at a value type or an immediate
(`AdceH.valOp`: so it runs, and writes, or exits `static` under a static call), and each block passes `go`:

* **Pending slots.**  A removed store makes its kind and slot operand pending; a kept store of that kind whose slot operand is
  the same (one SSA value, or one immediate) overwrites it, and the slot is no longer pending.  The block's terminator must find
  no slot pending: on the one path from a removed store the overwrite comes before any exit, call or read the block ends in.
  Between the two stores the runs differ only in the pending slots; after the overwrite they are equal.
* **Loads.**  While slots are pending, a kept load must be of the other kind, or at a slot provably another than each pending
  slot of its kind (`StoFwd.slotNe`): it reads the same word in both runs.  Persistent and transient storage are two maps.
* **Stores.**  A kept store of either kind, to any slot, writes both runs alike.
* **Anything else** while slots are pending depends on `pk`, whether a kept store has run earlier in the block.  A store runs
  only outside a static call (`Fe.EVM.sstore`, `tstore`), so once one has, the call is not static.  Then the statement must
  read and write no world and add no block (`memInst`: the pure instructions and the memory accesses): it does the same in
  both runs, `ub` and exits included, and keeps the blocks' addresses, so a slot operand keeps its word.  Or it may be an
  allocation (`allocInst`: `alloca`, `evm_malloc`) while every pending slot is an immediate: it reads and writes no world, so
  it does the same in both runs (`exhausted` included), and an immediate's word is no block's address.  Before that, the
  input may have exited `static` at the removed store, while the output goes on; so the statement must be total and keep the
  state (`pureInst`), and the output reaches the next store and exits `static` too.

Nothing else: no call or creation (which may read the slot or end the run with the world), no log, no allocation while a slot
operand that is a variable is pending (at `i256` it may hold a pointer, whose word a new block can change), no exit while a
slot is pending.  A removed store may come inside another's window (a chain of overwritten stores, or two slots at once).
-/

namespace Fe.Sonatina.Stage3.Place.StoDead

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.StoFwd (loadOf storeOf slotNe)

/-- A pure instruction: a binary operation, a comparison, `is_zero`, `not`, `neg` or a cast.  Its run reads of the state only
    the blocks' address words, writes nothing, and never exits or is `ub` (`H.stepInst` gives its value, or is stuck). -/
def pureInst : HInst → Bool
  | .base (.bin ..) | .base (.cmp ..) | .base (.isZero _) | .base (.not _) | .base (.neg _) | .base (.cast ..) => true
  | _ => false

/-- The EVM operations that access memory and no world: the loads, stores and copies of memory and the hash of it. -/
def memEvm (op : EvmOp) : Bool :=
  op == .mload || op == .mstore || op == .mstore8 || op == .keccak256 || op == .mcopy || op == .calldataCopy ||
    op == .codeCopy

/-- An instruction whose run neither reads nor writes the world, nor adds a block: a pure one or a memory access (`mload`,
    `mstore`, `memzero`, and `evm_mload`, `evm_mstore`, `evm_mstore8`, `evm_keccak256`, `evm_mcopy`, `evm_calldata_copy`,
    `evm_code_copy`).  No allocation: a slot operand at `i256` may hold a pointer, whose word a new block can change. -/
def memInst : HInst → Bool
  | .base (.mload ..) | .base (.mstore ..) | .base (.memzero ..) => true
  | .base (.evm op _) => memEvm op
  | i => pureInst i

/-- An allocation: `alloca` or `evm_malloc`.  It reads and writes no world, and adds a block. -/
def allocInst : HInst → Bool
  | .base (.alloca _) | .base (.malloc _) => true
  | _ => false

/-- The pending slots after the output's statement `s`, or `none` if `s` may not come while they are pending; `pk`: a kept store
    has run earlier in the block. -/
def step (pk : Bool) (P : List (Bool × Operand)) (s : HStmt) : Option (List (Bool × Operand)) :=
  match storeOf s.inst with
  | some (t, a, _) => some (P.filter fun p => !(p.1 == t && p.2 == a))
  | none =>
    match loadOf s.inst with
    | some (t, a) => if P.all (fun p => p.1 != t || slotNe p.2 a) then some P else none
    | none =>
      if P.isEmpty || pureInst s.inst ||
          pk && (memInst s.inst || allocInst s.inst && P.all fun p => p.2 matches .imm ..) then some P
      else none

/-- A statement the output may lack: a store with no results, its slot a word (`StoFwd.wordOp`: declared at `i256`, or an
    `i256` immediate) and its value a scalar (`AdceH.valOp`); its kind and slot. -/
def dropOf (decls : List (Nat × Ty)) (s : HStmt) : Option (Bool × Operand) :=
  match s.dsts, storeOf s.inst with
  | [], some (t, a, v) => if StoFwd.wordOp decls a && AdceH.valOp decls v then some (t, a) else none
  | _, _ => none

/-- The input's statements against the output's, with the pending slots `P` and `pk`.  An input statement is removed if it is a
    store `dropOf` allows and the input has more copies of it from here on than the output (so of equal stores the earliest are
    the removed ones), and its slot becomes pending; any other must be the output's next (`step`).  The block's end must find no
    slot pending. -/
def go (decls : List (Nat × Ty)) : Bool → List (Bool × Operand) → List HStmt → List HStmt → Bool
  | _, P, [], out => P.isEmpty && out.isEmpty
  | pk, P, s :: ss, out =>
    if (dropOf decls s).isSome && out.count s < (s :: ss).count s then
      go decls pk (match dropOf decls s with | some ta => if P.contains ta then P else ta :: P | none => P) ss out
    else
      out.head? = some s && match step pk P s with
        | some P' => go decls (pk || (storeOf s.inst).isSome) P' ss out.tail
        | none => false

/-- `f'` is `f` with overwritten storage stores removed. -/
def deadOk (f f' : HFunc) : Bool :=
  hPre f && f'.name == f.name && decide (f'.params = f.params) && decide (f'.rets = f.rets) &&
    f'.blocks.length == f.blocks.length &&
    (f'.blocks.zip f.blocks).all fun p =>
      p.1.id == p.2.id && decide (p.1.phis = p.2.phis) && decide (p.1.term = p.2.term) && go f.decls false [] p.2.body p.1.body

/-! ## The function after the hop (untrusted) -/

/-- The statements of `f`'s block without the stores `dropOf` allows that the output's block has fewer copies of (the earliest). -/
def mergeSto (decls : List (Nat × Ty)) : List HStmt → List HStmt → List HStmt
  | [], _ => []
  | s :: ss, out =>
    if (dropOf decls s).isSome && out.count s < (s :: ss).count s then mergeSto decls ss out
    else s :: mergeSto decls ss (if out.head? = some s then out.tail else out)

/-- `f` without the removable stores `f'` lacks. -/
def dropSto (f f' : HFunc) : HFunc :=
  if !f.blocks.any (fun b => b.body.any fun s => (storeOf s.inst).isSome) then f
  else
    let D := f.decls
    let B' := f'.blockMap
    { f with blocks := f.blocks.map fun b =>
      { b with body := mergeSto D b.body ((B'.find? b.id).map (·.body) |>.getD []) } }

theorem dropSto_name (f f' : HFunc) : (dropSto f f').name = f.name := by
  unfold dropSto; split <;> rfl

end Fe.Sonatina.Stage3.Place.StoDead
