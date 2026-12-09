import Fe.Sonatina.Cfg.AdceVia
import Fe.Sonatina.Cfg.InjHeap
import Fe.Sonatina.Cfg.Scope

/-!
# Dead `alloca`s, `evm_malloc`s and `obj.alloc`s (`s3/adce2`, `s3/adcex`, E1)

`AdceH` removes statements whose run leaves the state alone.  An `alloca` adds a block to H's memory
(the id `blocks.size`, any address word with `AddrOk`, any fresh bytes), so the input of a step that
removes an `alloca` whose result is used by nothing has a block the output lacks, and every later
block of the input has an id one more than the output's.  The relation is the block injection
`Rel.injLeSub` (`Cfg/InjHeap.lean`): the output's blocks map to input blocks of the same size, address
word and bytes, the input may have more (`StRelH.alloc_right`: only the input allocates, the states
stay related at the same world), and its heap counter may be larger.

`AdceAlloc.checkFunc structs f f'`: `f'` is `f` with some `alloca`s and `evm_malloc`s removed, and nothing
else: the same name, parameters, return types, blocks with the same ids, phis and terminators, statements
a subsequence of the input's whose removed ones are allocations `allocOk` accepts, none of whose results
is in `f'.ids`.  An `alloca` is `allocaOk` when its type has a size `n` with `1 + n < 2 ^ 256` (so that
the input has an address word to give: `AddrOk 1 n`; H's `alloca` of a larger type is stuck) and its
one result is declared at a pointer or `i256` (the pointer fits).  An `evm_malloc` is `mallocOk` when its
operand is an immediate that fits its width (the input is never stuck on it: an operand with no value or
an aggregate one would be) and its one result is declared at a pointer or `i256`.  An `obj.alloc` (the IR
before `obj_lower`) is `objAllocOk` under the condition of an `alloca`, its one result declared at a pointer,
an object reference or `i256`: it adds an object (`State.allocObj`, its cells unwritten), which only the
input has, as an `alloca`'s block.  An `alloca` and an `obj.alloc` have no operand, so nothing is asked of
the input's definedness.

What this does not see: the address word and the bytes of the block are the input's choice, and are
unobservable (`StRel`: no instruction resolves an access by address word, and a block no output block
maps to is never reached).  An `alloca` and an `obj.alloc` are not counted in the heap budget (`H/Sem.lean`).  An
`evm_malloc n` is: the input's `heapReq` grows by `align32 n` where the output's does not, and its run
ends `exhausted` where the sum reaches `heapBudget`.  That is an excuse the input's run may take
anywhere (`OutRefines`, `Matches`; `Rel.sres`'s `.ok`/`.halt` case), so the output's run, which does
not reach the budget, is still matched; and `Rel.injLeSub` relates the counters by `≤`, so the input
that is past the budget at a kept allocation ends `exhausted` too.  The address words the input gives
the blocks it allocates are free (`AddrOk`, no free pointer is observable): the removed block's is `1`, the
kept ones' are the output's.  The check is for the one class of removal `AdceH` cannot do;
`AdceAlloc.Via.checkFunc` (`Cfg/AdceAllocVia.lean`) composes it with `AdceH` and the removal of emptied
blocks.
-/

namespace Fe.Sonatina.Cfg.AdceAlloc

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.AdceH

/-- An `alloca` the input can run: a type of known size small enough for an address word, one result
    declared at a pointer or a word. -/
def allocaOk (structs : List (String × List Ty)) (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [(_, τ)], .base (.alloca ty) =>
    gepDst τ && match H.sizeOf structs H.sizeFuel ty with
      | some n => decide (1 + n < 2 ^ 256)
      | none => false
  | _, _ => false

/-- An `evm_malloc` the input can run, or exhaust the heap at: an immediate operand that fits its
    width, one result declared at a pointer or a word. -/
def mallocOk (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [(_, τ)], .base (.malloc (.imm b v)) => gepDst τ && decide (v < 2 ^ b)
  | _, _ => false

/-- An `obj.alloc` the input can run: a type of known size small enough for an address word, one result declared
    at a pointer, an object reference or a word. -/
def objAllocOk (structs : List (String × List Ty)) (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [(_, τ)], .objAlloc ty =>
    refDst τ && match H.sizeOf structs H.sizeFuel ty with
      | some n => decide (1 + n < 2 ^ 256)
      | none => false
  | _, _ => false

/-- A dead allocation `AdceAlloc` can remove: an `alloca`, an `evm_malloc` or an `obj.alloc`. -/
def allocOk (structs : List (String × List Ty)) (s : HStmt) : Bool :=
  allocaOk structs s || mallocOk s || objAllocOk structs s

/-- A block of the input `b` and of the output `b'`: the same id, phis and terminator; the
    statements merge, removing only dead allocations. -/
def blockOk (structs : List (String × List Ty)) (fresh : Nat → Bool) (b b' : HBlock) : Bool :=
  b'.id == b.id && decide (b'.phis = b.phis) && decide (b'.term = b.term) &&
    mergeOk (fun s => allocOk structs s && s.dsts.all fun d => fresh d.1) b.body b'.body

/-- `f'` is `f` with dead allocations removed. -/
def checkFunc (structs : List (String × List Ty)) (f f' : HFunc) : Bool :=
  let ids' := f'.idSet
  f'.name == f.name && decide (f'.params = f.params) && decide (f'.rets = f.rets) &&
    f'.blocks.length == f.blocks.length &&
    (f'.blocks.zip f.blocks).all fun p => blockOk structs (fun x => (ids'.find? x).isNone) p.2 p.1

/-- Why `checkFunc` rejects the pair, if it does. -/
def whyFunc (structs : List (String × List Ty)) (f f' : HFunc) : Option String :=
  if f'.name != f.name then some "the name differs"
  else if !decide (f'.params = f.params) then some "the parameters differ"
  else if !decide (f'.rets = f.rets) then some "the return types differ"
  else if f'.blocks.length != f.blocks.length then some "the block lists differ in length"
  else (f'.blocks.zip f.blocks).findSome? fun p =>
    if p.1.id != p.2.id then some s!"block {p.2.id}: the ids differ"
    else if !decide (p.1.phis = p.2.phis) then some s!"block {p.2.id}: the phis differ"
    else if !decide (p.1.term = p.2.term) then some s!"block {p.2.id}: the terminator differs"
    else (mergeWhy (fun s => allocOk structs s && s.dsts.all fun d => !f'.ids.contains d.1)
      (fun s => if allocOk structs s then "the result of a removed allocation is named in the output"
        else "a statement that is not an allocation the check can remove") p.2.body p.1.body).map
      (s!"block {p.2.id}: " ++ ·)

/-! ## What an accepted pair is -/

/-- A removed allocation: one `allocOk` accepts, none of whose results is named in `f'`. -/
def RmAlloc (structs : List (String × List Ty)) (f' : HFunc) (s : HStmt) : Prop :=
  allocOk structs s = true ∧ ∀ d ∈ s.dsts, d.1 ∉ f'.ids

def BlockRm (structs : List (String × List Ty)) (f' : HFunc) (b' b : HBlock) : Prop :=
  b'.id = b.id ∧ b'.phis = b.phis ∧ b'.term = b.term ∧ Merge (RmAlloc structs f') b'.body b.body

structure Spec (structs : List (String × List Ty)) (f f' : HFunc) : Prop where
  params : f'.params = f.params
  blocks : List.Forall₂ (BlockRm structs f') f'.blocks f.blocks

theorem checkFunc_spec {structs : List (String × List Ty)} {f f' : HFunc}
    (h : checkFunc structs f f' = true) : Spec structs f f' := by
  simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨-, hparams⟩, -⟩, hlen⟩, hall⟩ := h
  refine ⟨hparams, ?_⟩
  rw [List.forall₂_iff_zip]
  refine ⟨hlen, fun {b' b} hm => ?_⟩
  have hb := hall (b', b) hm
  simp only [blockOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  obtain ⟨⟨⟨hid, hphis⟩, hterm⟩, hbody⟩ := hb
  refine ⟨hid, hphis, hterm, Merge.mono (fun s hs => ?_) (mergeOk_spec hbody)⟩
  simp only [Bool.and_eq_true, List.all_eq_true, HFunc.not_in_idSet] at hs
  exact ⟨hs.1, fun d hd => not_mem_of_not_contains (hs.2 d hd)⟩

end Fe.Sonatina.Cfg.AdceAlloc
