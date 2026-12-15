import Fe.Sonatina.Link2.HeapHalt

/-!
# Tests of the rules for the memory builtins (`HeapSim.lean`, `HeapHalt.lean`)

Each test is decided by the kernel.  The body allocates a block, writes it, hashes it, logs it and returns it; each
refusal changes one thing: where the pointer points, what is written, what U does instead, what holds the value.
-/

namespace Fe.Link2.HeapSimTests

open Fe.IR
open Fe.Sonatina.H (HStmt HInst HTerm)

/-! ## The program: a `u256`, a `*u8`, a unit, and the builtins -/

private def ty (name : String) (kind : TyKind) : TypeInfo :=
  { name, kind, memory := none, storage := none, pinned := none, dynString := false, dropGlue := false
    needsDrop := false, dropImpl := none }

private def fn (bn : Builtin) (ps : Array TypeId) (res : TypeId) : Func :=
  { name := "", mayReturn := true, kind := .intrinsic (.builtin bn) ps res #[] }

/-- Builtins 0 to 10. -/
private def P : Program :=
  { version := 1, target := default, contract := default
    types := #[ty "u256" (.int 256 false), ty "*u8" (.ptr 2 default), ty "()" (.tuple #[]), ty "u8" (.int 8 false)]
    funcs := #[fn .Malloc #[0] 1, fn .Mstore #[1, 0] 2, fn .ZeroMem #[1, 0] 2, fn .PtrOffsetBytes #[1, 0] 1,
      fn .Keccak256 #[1, 0] 0, fn .Log1 #[1, 0, 0] 2, fn .Mload #[1] 0, fn .Revert #[1, 0] 2, fn .ReturnData #[1, 0] 2,
      fn .ReturnDataCopy #[1, 0, 0] 2, fn .Malloc #[0] 0] }

private def b : Body :=
  { (default : Body) with values := (Array.replicate 12 (default : ValueInfo)) }

/-- N's value `n` is U's `n + 10`, but for 5, the immediate 32, and 9, held nowhere. -/
private def r : FnRec :=
  { symbol := "f", origin := .body 0 [] false, params := [], ret := .erased, prologue := [], blocks := []
    helpers := [], roots := [], stmts := [], phis := [], paramStores := [], edges := [], sides := [], terms := []
    values := [(0, .value 10), (1, .value 11), (2, .value 12), (3, .value 13), (4, .value 14), (5, .imm 256 32),
      (6, .value 16), (7, .value 17), (8, .value 18)] }

/-- 0 a pointer, 1 and 5 words; U has defined their values. -/
private def a : Abs :=
  { dN := [(0, .memWord), (1, .word 256 false), (5, .word 256 false), (7, .word 8 false)], dU := [10, 11, 17]
    slots := default }

/-- U's `10` points at a block of 64 bytes, its first word written; `11` is unknown. -/
private def F : AbsU := { vals := [(10, .ptr 0 0)], blks := [.heap 64 [(0, 32)]] }

private def st (v g : Nat) (args : List Nat) (effs : Array EffectArg := #[]) : Statement :=
  ⟨0, .define v (.call default g (args.map fun x => ⟨x, default⟩).toArray effs)⟩

private def i256 : Fe.Sonatina.Ty := .int 256

private def ok (s : Statement) (seg : List HStmt) (budget : Nat := 64) (F : AbsU := F) (a : Abs := a) : Bool :=
  (heapOk P b r [] budget a F s seg).isSome

private def w32 : Fe.Sonatina.Operand := .imm 256 32

/-! ## `malloc` -/

private def mallocSeg (n : Nat) : List HStmt :=
  [⟨[(20, .ptr (.int 8))], .base (.malloc (.imm 256 n))⟩, ⟨[(12, i256)], .base (.cast .ptrToInt (.var 20) i256)⟩]

theorem accept_malloc : ok (st 2 0 [5]) (mallocSeg 32) = true := by decide +kernel

/-- What it takes is counted, the pointer is a memory address, the block is new and unwritten. -/
theorem accept_malloc_after :
    (heapOk P b r [] 64 a F (st 2 0 [5]) (mallocSeg 32)).map (fun x =>
      (x.1.spent, x.1.cls 2 == some .memWord, x.2.blks.length, x.2.reads (x.2.op (.var 12)) 32,
        (x.2.write (x.2.op (.var 12)) 32).isSome)) = some (32, true, 2, false, true) := by
  decide +kernel

/-- More than the function's budget, or no budget. -/
theorem reject_budget : ok (st 2 0 [5]) (mallocSeg 32) (budget := 31) = false ∧
    ok (st 2 0 [5]) (mallocSeg 32) (budget := 0) = false ∧
    ok (st 2 0 [5]) (mallocSeg 32) (a := { a with spent := 33 }) = false := by
  decide +kernel

/-- U allocates another size than N asks for. -/
theorem reject_malloc_size : ok (st 2 0 [5]) (mallocSeg 64) = false := by decide +kernel

/-- A length U does not know. -/
theorem reject_malloc_unknown :
    ok (st 2 0 [1]) [⟨[(20, i256)], .base (.malloc (.var 11))⟩,
      ⟨[(12, i256)], .base (.cast .ptrToInt (.var 20) i256)⟩] = false := by
  decide +kernel

/-- The value is held elsewhere; the pointer's value is defined already; the builtin gives a `u256`. -/
theorem reject_malloc_value : ok (st 3 0 [5]) (mallocSeg 32) = false ∧
    ok (st 2 0 [5]) (mallocSeg 32) (a := { a with dU := 20 :: a.dU }) = false ∧
    ok (st 2 10 [5]) (mallocSeg 32) = false := by
  decide +kernel

/-! ## Writes -/

theorem accept_mstore : ok (st 9 1 [0, 1]) [⟨[], .base (.mstore (.var 10) (.var 11) i256)⟩] = true := by
  decide +kernel

theorem accept_zero : ok (st 9 2 [0, 5]) [⟨[], .base (.memzero (.var 10) w32)⟩] = true := by decide +kernel

theorem accept_returnDataCopy :
    ok (st 9 9 [0, 1, 5]) [⟨[], .base (.evm .returnDataCopy [.var 10, .var 11, w32])⟩] = true := by
  decide +kernel

/-- A pointer 33 bytes into the block of 64: the word crosses its end.  A pointer of which nothing is known. -/
theorem reject_mstore_outside :
    ok (st 9 1 [0, 1]) [⟨[], .base (.mstore (.var 10) (.var 11) i256)⟩] (F := { F with vals := [(10, .ptr 0 33)] }) =
      false ∧
    ok (st 9 1 [0, 1]) [⟨[], .base (.mstore (.var 10) (.var 11) i256)⟩] (F := { F with vals := [] }) = false := by
  decide +kernel

/-- An object is no heap block: the rules of heap accesses do not write it. -/
theorem reject_mstore_object :
    ok (st 9 1 [0, 1]) [⟨[], .base (.mstore (.var 10) (.var 11) i256)⟩] (F := { F with blks := [.obj 64 []] }) =
      false := by
  decide +kernel

/-- The operands swapped; another operand; a store of a byte's type; an N value of a byte's type. -/
theorem reject_mstore_operands :
    ok (st 9 1 [0, 1]) [⟨[], .base (.mstore (.var 11) (.var 10) i256)⟩] = false ∧
    ok (st 9 1 [0, 1]) [⟨[], .base (.mstore (.var 10) (.var 17) i256)⟩] = false ∧
    ok (st 9 1 [0, 1]) [⟨[], .base (.mstore (.var 10) (.var 11) (.int 8))⟩] = false ∧
    ok (st 9 1 [0, 7]) [⟨[], .base (.mstore (.var 10) (.var 17) i256)⟩] = false := by
  decide +kernel

/-- A pointer stored in the heap: no address is written there as a word. -/
theorem reject_mstore_pointer :
    ok (st 9 1 [0, 0]) [⟨[], .base (.mstore (.var 10) (.var 10) i256)⟩] = false := by
  decide +kernel

/-- No instruction, two instructions, an effect argument. -/
theorem reject_mstore_shape : ok (st 9 1 [0, 1]) [] = false ∧
    ok (st 9 1 [0, 1]) [⟨[], .base (.mstore (.var 10) (.var 11) i256)⟩,
      ⟨[], .base (.mstore (.var 10) (.var 11) i256)⟩] = false ∧
    ok (st 9 1 [0, 1] #[default]) [⟨[], .base (.mstore (.var 10) (.var 11) i256)⟩] = false := by
  decide +kernel

/-! ## Reads -/

theorem accept_keccak : ok (st 4 4 [0, 5]) [⟨[(14, i256)], .base (.evm .keccak256 [.var 10, w32])⟩] = true := by
  decide +kernel

theorem accept_mload : ok (st 4 6 [0]) [⟨[(14, i256)], .base (.mload (.var 10) i256)⟩] = true := by decide +kernel

theorem accept_log :
    ok (st 9 5 [0, 5, 1]) [⟨[], .base (.evm (.log 1) [.var 10, w32, .var 11])⟩] = true := by
  decide +kernel

/-- The second word of the block is not written. -/
theorem reject_unwritten :
    ok (st 4 6 [0]) [⟨[(14, i256)], .base (.mload (.var 10) i256)⟩] (F := { F with vals := [(10, .ptr 0 32)] }) =
      false ∧
    ok (st 4 4 [0, 5]) [⟨[(14, i256)], .base (.evm .keccak256 [.var 10, w32])⟩]
      (F := { F with vals := [(10, .ptr 0 1)] }) = false := by
  decide +kernel

/-- The result is held by a U value defined already, or by none. -/
theorem reject_result :
    ok (st 4 6 [0]) [⟨[(14, i256)], .base (.mload (.var 10) i256)⟩] (a := { a with dU := 14 :: a.dU }) = false ∧
    ok (st 9 6 [0]) [⟨[(14, i256)], .base (.mload (.var 10) i256)⟩] = false ∧
    ok (st 4 6 [0]) [⟨[(15, i256)], .base (.mload (.var 10) i256)⟩] = false := by
  decide +kernel

/-- A topic too many, a topic's number that is not U's, another topic. -/
theorem reject_log :
    ok (st 9 5 [0, 5, 1]) [⟨[], .base (.evm (.log 2) [.var 10, w32, .var 11, .var 11])⟩] = false ∧
    ok (st 9 5 [0, 5, 1]) [⟨[], .base (.evm (.log 2) [.var 10, w32, .var 11])⟩] = false ∧
    ok (st 9 5 [0, 5, 1]) [⟨[], .base (.evm (.log 1) [.var 10, w32, w32])⟩] = false := by
  decide +kernel

/-! ## Offsets -/

theorem accept_offset :
    (heapOk P b r [] 64 a F (st 6 3 [0, 5]) [⟨[(16, i256)], .base (.bin .add (.var 10) w32)⟩]).map (fun x =>
      (x.1.cls 6 == some .memWord, (x.2.op (.var 16)).same (.ptr 0 32))) = some (true, true) := by
  decide +kernel

/-- Past the end of the block, by an unknown length, subtracted. -/
theorem reject_offset :
    ok (st 6 3 [0, 5]) [⟨[(16, i256)], .base (.bin .add (.var 10) w32)⟩] (F := { F with vals := [(10, .ptr 0 33)] }) =
      false ∧
    ok (st 6 3 [0, 1]) [⟨[(16, i256)], .base (.bin .add (.var 10) (.var 11))⟩] = false ∧
    ok (st 6 3 [0, 5]) [⟨[(16, i256)], .base (.bin .sub (.var 10) w32)⟩] = false := by
  decide +kernel

/-! ## Aliases -/

/-- Value 10 is value 0's alias: both are U's `10`. -/
private def ali (e : Expr) : Bool :=
  (aliasOk P b { r with values := (10, .value 10) :: r.values } a ⟨0, .define 10 e⟩).isSome

theorem accept_alias : ali (.forward ⟨0, default⟩) = true ∧ ali (.pointerCast ⟨0, default⟩ 1) = true := by
  decide +kernel

/-- A value U holds elsewhere, a value that is no memory address, a cast to a number. -/
theorem reject_alias : (aliasOk P b r a ⟨0, .define 2 (.forward ⟨0, default⟩)⟩).isSome = false ∧
    ali (.forward ⟨1, default⟩) = false ∧ ali (.pointerCast ⟨0, default⟩ 0) = false := by
  decide +kernel

/-! ## Halts -/

private def haltOk (s : Statement) (t : HTerm) (F : AbsU := F) : Bool := heapHaltOk P r a F s t

theorem accept_revert : haltOk (st 9 7 [0, 5]) (.base (.evmRevert (.var 10) w32)) = true := by decide +kernel

theorem accept_return : haltOk (st 9 8 [0, 5]) (.base (.evmReturn (.var 10) w32)) = true := by decide +kernel

/-- A return for a revert and a revert for a return; another length; bytes not written. -/
theorem reject_halt :
    haltOk (st 9 7 [0, 5]) (.base (.evmReturn (.var 10) w32)) = false ∧
    haltOk (st 9 8 [0, 5]) (.base (.evmRevert (.var 10) w32)) = false ∧
    haltOk (st 9 8 [0, 5]) (.base (.evmReturn (.var 10) (.imm 256 0))) = false ∧
    haltOk (st 9 8 [0, 5]) (.base (.evmReturn (.var 10) w32)) (F := { F with vals := [(10, .ptr 0 32)] }) = false := by
  decide +kernel

end Fe.Link2.HeapSimTests
