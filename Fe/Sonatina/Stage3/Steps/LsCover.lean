import Fe.Sonatina.Stage3.Steps.LsPlan

/-!
# Overwritten `memzero`s and `mstore`s: the check (`load_store`, hop E1)

`load_store` removes a `memzero p n` that the statements after it in its block overwrite before anything can read or observe
memory: the zero-fill of a fresh `evm_malloc` buffer that the `mstore`s after it fill (`memzero v21 32; mstore v21 v20;
evm_return v21 32`).  It also removes a `memzero p 0`, which writes nothing, and an `mstore` that the statements after it
overwrite.

`covOk structs f f'` accepts `f'` when `f` is in strict SSA form (`hPre`) and `f'` is `f` with some statements removed (`go`,
block by block: the same name, parameters, return types, block ids, phis and terminators), each `memzero (var a) (imm n)` or
`mstore (var a) v ty` (`n = 32`) with `a` declared at a value type (`AdceH.scalarOp`: strict SSA binds `a` there to a value that
fits it) and, for the `mstore`, `v` a value of the value type `ty` (`AdceH.valOp`, `AdceH.opTy`), so that the input steps at the
statement: it writes `n` bytes, or it is `ub`; and

* `n = 0`: the statement writes nothing (`State.range` of no bytes is `.empty`); or
* `n > 0`, and the **window** after it in the output covers its `n` bytes (`step`).  From the place of the removed statement,
  while some of the `n` bytes are pending, each statement of the output must be

  - a binary operation or a cast: it reads no memory, keeps the state, and cannot exit or be `ub` (`H.binVal`, `H.castVal`);
  - an `mstore` or a `memzero`: it writes memory, reads none, and cannot exit; it may be `ub` (out of its block), which the
    input, at the same statement with the same address, is too;
  - an `evm_mcopy d s m` of an immediate length `m` to a known `d`, from an `s` that reads back to another root than `d`
    (`srcOk`: `MemAvail.norm` of both gives a root, and the two roots differ): it reads only the block of `s`'s root, which
    two distinct roots make another block than the window's (`LsAvail.RootInv`), where the two runs agree.  A source that
    is not root-derived (a parameter, a loaded pointer) is refused.

  Nothing else: no load, no call, no other `evm_*` instruction (no `evm_return`, `evm_revert`, `evm_keccak256`, `evm_log*`,
  ...), and the window must close before the block's terminator, so no read and no exit can see the bytes before they are
  rewritten.  An `mstore` of a value type at an operand of known offset `d` rewrites the bytes `[d, d + 32)`, a `memzero` or
  an `evm_mcopy` of an immediate `m` bytes the bytes `[d, d + m)`; any other write (an aggregate `mstore`, a `memzero` of a
  variable length, an address of unknown offset) rewrites nothing the check counts.  The window knows `a` (offset 0) and each result of one of its
  statements that is `add y k` or `add k y` of a known `y` and an `i256` immediate `k` (offset of `y` plus `k`), or a cast that
  keeps a pointer of a known `y` (`bitcast` to a pointer or to `i256`, `ptr_to_int` to `i256`, `int_to_ptr` to a pointer: the
  offset of `y`); a statement that defines a known value makes it unknown first.  No statement is removed inside a window.

Freshness of the buffer is not needed: every byte the removed statement would zero is rewritten, in the input and the output
alike, before the run can read or observe it.
-/

namespace Fe.Sonatina.Stage3.Place.LsCover

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Byte ranges `[lo, hi)`, as offsets from the removed statement's address. -/
abbrev Pend := List (Nat × Nat)

/-- The ranges without the bytes `[lo, hi)`. -/
def Pend.sub (U : Pend) (lo hi : Nat) : Pend :=
  U.flatMap fun p => [(p.1, min p.2 lo), (max p.1 hi, p.2)].filter fun q => decide (q.1 < q.2)

/-- The values a window knows, each with its offset from the removed statement's address. -/
abbrev Track := List (Nat × Nat)

/-- The offset of an operand the window knows. -/
def offOf (T : Track) : Operand → Option Nat
  | .var x => T.lookup x
  | .imm _ _ => none

/-- A cast that keeps a pointer (`H.castVal`). -/
def keepsPtr : CastOp → Ty → Bool
  | .bitcast, .ptr _ | .bitcast, .int 256 | .ptrToInt, .int 256 | .intToPtr, .ptr _ => true
  | _, _ => false

/-- The offset of the value an instruction computes from a known one: `add` of a known value and an `i256` immediate (the
    offset plus the immediate), or a cast that keeps a pointer (the offset). -/
def resOff (T : Track) : HInst → Option Nat
  | .base (.bin .add (.var y) (.imm 256 k)) | .base (.bin .add (.imm 256 k) (.var y)) => (T.lookup y).map (· + k)
  | .base (.cast op (.var y) ty) => if keepsPtr op ty then T.lookup y else none
  | _ => none

/-- The known values after a statement: its results are forgotten, then its one result is known if `resOff` gives its offset. -/
def trackStep (T : Track) (s : HStmt) : Track :=
  let T' := T.filter fun p => !(s.dsts.any (·.1 == p.1))
  match s.dsts, resOff T s.inst with
  | [(x, _)], some d => (x, d) :: T'
  | _, _ => T'

/-- The bytes a statement of a window rewrites at a known offset: the offset and the count. -/
def written (T : Track) (s : HStmt) : Option (Nat × Nat) :=
  match s.inst with
  | .base (.mstore p _ ty) => if Ty.value ty then (offOf T p).map (·, 32) else none
  | .base (.memzero p (.imm _ m)) | .base (.evm .mcopy [p, _, .imm _ m]) => (offOf T p).map (·, m)
  | _ => none

/-- The destination and the source of an `evm_mcopy` read back to two roots (`MemAvail.norm`), and the two differ. -/
def srcOk (structs : List (String × List Ty)) (f : HFunc) : Operand → Operand → Bool
  | .var d, .var s =>
    match MemAvail.norm structs f MemAvail.normFuel (.var d), MemAvail.norm structs f MemAvail.normFuel (.var s) with
    | some (rd, _), some (rs, _) => rd != rs
    | _, _ => false
  | _, _ => false

/-- The instructions a window may hold: they call nothing, cannot exit, and read no memory but, for an `evm_mcopy` to a known
    value, the block of another root than its destination's. -/
def winInst (structs : List (String × List Ty)) (f : HFunc) (T : Track) : HInst → Bool
  | .base (.bin ..) | .base (.cast ..) | .base (.mstore ..) | .base (.memzero ..) => true
  | .base (.evm .mcopy [d, s, .imm _ _]) => (offOf T d).isSome && srcOk structs f d s
  | _ => false

/-- The bytes still pending after the output's statement `s`. -/
def pendAfter (T : Track) (U : Pend) (s : HStmt) : Pend :=
  match written T s with
  | some (d, m) => U.sub d (d + m)
  | none => U

/-- The window after the output's statement `s`: `none` if `s` may not be in a window, `some none` once no byte is pending. -/
def step (structs : List (String × List Ty)) (f : HFunc) (T : Track) (U : Pend) (s : HStmt) :
    Option (Option (Track × Pend)) :=
  if winInst structs f T s.inst then some (if (pendAfter T U s).isEmpty then none else some (trackStep T s, pendAfter T U s))
  else none

/-- A statement the output may lack, `a` declared at a value type: `memzero (var a) (imm n)`, or `mstore (var a) v ty` of a
    value `v` of the value type `ty` (`AdceH.valOp`: declared there, or an immediate that fits it), which writes 32 bytes; its
    address and byte count. -/
def dropOf (decls : List (Nat × Ty)) (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [], .base (.memzero (.var a) (.imm _ n)) => if AdceH.scalarOp decls (.var a) then some (a, n) else none
  | [], .base (.mstore (.var a) v ty) =>
    if AdceH.scalarOp decls (.var a) && AdceH.valOp decls v && decide (AdceH.opTy decls v = some ty) then some (a, 32)
    else none
  | _, _ => none

/-- The input's statements `inp` against the output's `out`, inside a window `w` or outside one (`none`): an input statement that
    is the output's next is kept (inside a window, `step` reads it); any other is removed, outside a window, if `dropOf` allows
    it, and then opens a window for its bytes, if it has any.  The block's end must be outside a window. -/
def go (structs : List (String × List Ty)) (f : HFunc) : Option (Track × Pend) → List HStmt → List HStmt → Bool
  | w, [], out => w.isNone && out.isEmpty
  | w, s :: ss, out =>
    if out.head? = some s then
      match w with
      | none => go structs f none ss out.tail
      | some (T, U) => match step structs f T U s with
        | some w' => go structs f w' ss out.tail
        | none => false
    else w.isNone && match dropOf f.decls s with
      | some (a, n) => go structs f (if n = 0 then none else some ([(a, 0)], [(0, n)])) ss out
      | none => false

/-- `f'` is `f` with overwritten `memzero`s and `mstore`s, and `memzero`s of no bytes, removed. -/
def covOk (structs : List (String × List Ty)) (f f' : HFunc) : Bool :=
  hPre f && f'.name == f.name && decide (f'.params = f.params) && decide (f'.rets = f.rets) &&
    f'.blocks.length == f.blocks.length &&
    (f'.blocks.zip f.blocks).all fun p =>
      p.1.id == p.2.id && decide (p.1.phis = p.2.phis) && decide (p.1.term = p.2.term) && go structs f none p.2.body p.1.body

/-- Why `covOk` refuses (a diagnostic). -/
def whyCov (structs : List (String × List Ty)) (f f' : HFunc) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else if !(f'.name == f.name && decide (f'.params = f.params) && decide (f'.rets = f.rets) &&
      f'.blocks.length == f.blocks.length) then some "the signatures or the block counts differ"
  else (f'.blocks.zip f.blocks).findSome? fun p =>
    if !(p.1.id == p.2.id && decide (p.1.phis = p.2.phis) && decide (p.1.term = p.2.term)) then
      some s!"block {p.2.id}: the ids, phis or terminators differ"
    else if !go structs f none p.2.body p.1.body then
      some s!"block {p.2.id}: a removed statement is not a memzero of no bytes, or a memzero or mstore the statements after it \
        rewrite before a read"
    else none

/-! ## The function after the hop (untrusted) -/

/-- The window from a removed statement's place closes over the statements `ss` after it. -/
def closes (structs : List (String × List Ty)) (f : HFunc) (T : Track) (U : Pend) : List HStmt → Bool
  | [] => false
  | s :: ss => match step structs f T U s with
    | some none => true
    | some (some (T', U')) => closes structs f T' U' ss
    | none => false

/-- The input may lack the statement `s`, followed by `ss`: a `dropOf` statement of no bytes, or whose window closes. -/
def droppable (structs : List (String × List Ty)) (f : HFunc) (s : HStmt) (ss : List HStmt) : Bool :=
  match dropOf f.decls s with
  | some (a, n) => n == 0 || closes structs f [(a, 0)] [(0, n)] ss
  | none => false

/-- The statements of `f`'s block without the droppable statements that the output's block lacks. -/
def mergeCov (structs : List (String × List Ty)) (f : HFunc) : List HStmt → List HStmt → List HStmt
  | [], _ => []
  | s :: ss, [] => if droppable structs f s ss then mergeCov structs f ss [] else s :: mergeCov structs f ss []
  | s :: ss, t :: ts =>
    if s = t then s :: mergeCov structs f ss ts
    else if droppable structs f s ss then mergeCov structs f ss (t :: ts)
    else s :: mergeCov structs f ss (t :: ts)

/-- `f` without the droppable statements that `f'` lacks. -/
def dropCov (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  { f with blocks := f.blocks.map fun b =>
    { b with body := mergeCov structs f b.body ((f'.blocks.find? (·.id == b.id)).map (·.body) |>.getD []) } }

end Fe.Sonatina.Stage3.Place.LsCover
